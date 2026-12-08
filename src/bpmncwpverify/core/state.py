from collections.abc import Iterable, Iterator
from itertools import chain
from typing import Any, Protocol, cast

from antlr4 import CommonTokenStream, InputStream, ParseTreeWalker
from antlr4.error.ErrorListener import ConsoleErrorListener, ErrorListener
from antlr4.error.ErrorStrategy import ParseCancellationException
from antlr4.Token import Token
from antlr4.tree.Tree import TerminalNode, TerminalNodeImpl
from returns.converters import maybe_to_result
from returns.functions import not_
from returns.maybe import Maybe, Nothing, Some
from returns.pipeline import flow, is_successful
from returns.pointfree import bind_result
from returns.result import Failure, Result, Success, safe

from bpmncwpverify.antlr.StateLexer import StateLexer
from bpmncwpverify.antlr.StateListener import StateListener
from bpmncwpverify.antlr.StateMmdLexer import StateMmdLexer
from bpmncwpverify.antlr.StateMmdParser import StateMmdParser
from bpmncwpverify.antlr.StateParser import StateParser
from bpmncwpverify.core import typechecking
from bpmncwpverify.core.error import (
    Error,
    ExpressionParseError,
    NotInitializedError,
    SourceLocation,
    StartExpressionDisallowedAssignemntError,
    StateAntlrWalkerError,
    StateArraySizeError,
    StateMultipleDefinitionError,
    StateSyntaxError,
    UnassignedArrayError,
    UnassignedConstError,
    UnassignedVariableError,
)
from bpmncwpverify.core.source_map import locate_parse_error


class HasText(Protocol):
    def getText(self) -> str | None: ...


def antlr_get_terminal_children(
    ctx: Any,
) -> list[TerminalNodeImpl]:
    """
    Returns a list of nodes of type ID from a node of type ID set

    Args:
        ctx (StateParser.Id_setContext): Node where list of IDs can be traversed
    """
    return [antlr_get_terminal_node_impl(i) for i in ctx.ID()]


def antlr_get_id_set_context(ctx: Any) -> Maybe[StateParser.Id_setContext]:
    """
    Verifies if node is of type ID set

    Args:
        ctx (Any): The node to check if it is of type ID set

    Returns:
        StateParser.Id_setContext: Node if node is of type ID set
        None: If node is of type None
        AssertionError: If node is not None and not of type ID set
    """
    if ctx is None:
        return Nothing
    assert hasattr(ctx, "ID")
    return Some(ctx)


def antlr_get_terminal_node_impl(node: TerminalNode | None) -> TerminalNodeImpl:
    """
    Verifies and returns the node if node is a terminal node/leaf node, AssertionError otherwise

    Args:
        ctx (TerminalNode | None): The node to check if it is a leaf node
    """
    assert node is not None
    assert isinstance(node, TerminalNodeImpl)
    return node


def antlr_get_text(node: HasText) -> str:
    """
    Returns the text within the node

    Args:
        ctx (TerminalNodeImpl | StateParser.TypeContext): The node to retrieve the text
    """
    text: str | None = node.getText()
    assert text is not None
    return text


def antlr_get_type_from_type_context(
    ctx: StateParser.Const_var_declContext
    | StateParser.Var_declContext
    | StateParser.Array_declContext,
) -> str:
    """
    Returns the type contained in a Type node

    Args:
        ctx (StateParser.Const_var_declContext | StateParser.Var_declContext | StateParser.Array_declContext): The node to retrieve the type
    """
    if isinstance(
        ctx, StateParser.Array_declContext | StateMmdParser.Array_declContext
    ):
        type_context = ctx.primitive_type()  # type: ignore[no-untyped-call]
    else:
        type_context = ctx.type_()  # type: ignore[no-untyped-call]

    assert type_context is not None
    return antlr_get_text(type_context)


class ThrowingErrorListener(ErrorListener):  # type: ignore[misc]
    """
    Used to replace default error listener
    """

    def __init__(self) -> None:
        """
        Initialize ThrowingErrorListener object
        """
        super().__init__()

    def syntaxError(
        self,
        recognizer: Any,
        offendingSymbol: Any,
        line: int,
        column: int,
        msg: str,
        e: Exception,
    ) -> None:
        """
        Raises ParseCancellationException when a syntax error is encountered

        Args:
            recognizer (Any): Either the parser or lexer that encountered the error
            offendingSymbol (Any): Token/symbol that caused syntax error
            line (int): Line where error occured
            column (int): Position in line where error occured
            msg (str): Error message passed along by the recognizer
            e (Exception): Exception associated with error
        """
        msg = f"line {line}:{column + 1} {msg}"
        exception = ParseCancellationException(msg)
        length = (
            max(0, offendingSymbol.stop - offendingSymbol.start + 1)
            if offendingSymbol is not None
            else 0
        )
        setattr(exception, "location", SourceLocation(line, column + 1, length))
        raise exception


def _get_parser(file_contents: str) -> Result[StateParser, Error]:
    """
    Returns an StateParser object if the contents of the file are valid, error otherwise

    Args:
        file_contents (str): Contents of the file
    """
    # Create InputStream object with contents of the file
    input_stream = InputStream(file_contents)
    # Create StateLexer object with previously created InputStream object to tokenize file contents
    lexer = StateLexer(input_stream)
    # Create a CommonTokenStream object with the tokens in StateLexer object
    stream = CommonTokenStream(lexer)
    # Create StateParser object with previously created CommonTokenStream object
    parser = StateParser(stream)
    # Remove default error listener from StateParser object
    parser.removeErrorListener(ConsoleErrorListener.INSTANCE)  # type: ignore[unused-ignore]
    # Add new error listener with ThrowingErrorListener object
    parser.addErrorListener(ThrowingErrorListener())  # type: ignore[unused-ignore]
    return Success(parser)


def _get_mmd_parser(file_contents: str) -> Result[StateMmdParser, Error]:
    """Create a Mermaid state parser with fail-fast lexer/parser errors."""
    input_stream = InputStream(file_contents)
    lexer = StateMmdLexer(input_stream)
    lexer.removeErrorListener(ConsoleErrorListener.INSTANCE)  # type: ignore[unused-ignore]
    lexer.addErrorListener(ThrowingErrorListener())  # type: ignore[unused-ignore]
    stream = CommonTokenStream(lexer)
    parser = StateMmdParser(stream)
    parser.removeErrorListener(ConsoleErrorListener.INSTANCE)  # type: ignore[unused-ignore]
    parser.addErrorListener(ThrowingErrorListener())  # type: ignore[unused-ignore]
    return Success(parser)


def _parse_mmd_state(
    parser: StateMmdParser,
) -> Result[StateMmdParser.StateFileContext, Error]:
    return safe(parser.stateFile)().alt(
        lambda exc: locate_parse_error(StateSyntaxError(str(exc)), exc)
    )


def _parse_state(parser: StateParser) -> Result[StateParser.StateFileContext, Error]:
    result: Result[StateParser.StateFileContext, Error] = safe(parser.stateFile)().alt(
        lambda exc: locate_parse_error(StateSyntaxError(str(exc)), exc)
    )
    return result


class DeclLoc:
    """
    Parent class for all types of variable declarations, stores location of variable declaration
    """

    __slots__ = ["col", "line"]

    def __init__(self, line: Maybe[int], col: Maybe[int]) -> None:
        """
        Initialize DeclLoc object

        Args:
            line (Maybe[int]): Possible line number of variable declaration
            col (Maybe[int]): Possible character position in the line of variable declaration
        """
        self.line = line
        self.col = col


class AllowedValueDecl(DeclLoc):
    """
    Values allowed to be associated with said variable declaration
    """

    __slots__ = ["value"]

    def __init__(
        self, value: str, line: Maybe[int] = Nothing, col: Maybe[int] = Nothing
    ) -> None:
        """
        Initialize AllowedValueDecl object

        Args:
            value (str): Value associated with the variable declaration
            line (Maybe[int], optional): Possible line number of variable declaration. Defaults to Nothing
            col (Maybe[int], optional): Possible character position in the line of variable declaration. Defaults to Nothing
        """
        super().__init__(line, col)
        self.value = value


class ConstDecl(DeclLoc):
    """
    Represents constant varaible declaration using keyword const
    """

    __slots__ = ["id", "init", "type_"]

    def __init__(
        self,
        id: str,
        type_: str,
        line: Maybe[int] = Nothing,
        col: Maybe[int] = Nothing,
    ) -> None:
        """
        Initialize ConstDecl object

        Args:
            id (str): Variable name
            type_ (str): Variable type
            init (AllowedValueDecl): Variable value
            line (Maybe[int], optional): Possible line number of variable declaration. Defaults to Nothing
            col (Maybe[int], optional): Possible character position in the line of variable declaration. Defaults to Nothing
        """
        super().__init__(line, col)
        self.id = id
        self.type_ = type_
        self.init: Maybe[AllowedValueDecl] = Nothing


class EnumDecl(DeclLoc):
    """
    Represents enumeration varaible declaration using keyword enum
    """

    __slots__ = ["id", "values"]

    def __init__(
        self,
        id: str,
        values: list[AllowedValueDecl],
        line: Maybe[int] = Nothing,
        col: Maybe[int] = Nothing,
    ) -> None:
        """
        Initialize EnumDecl object

        Args:
            id (str): Variable name
            values (list[AllowedValueDecl]): Variable values
            line (Maybe[int], optional): Possible line number of variable declaration. Defaults to Nothing
            col (Maybe[int], optional): Possible character position in the line of variable declaration. Defaults to Nothing
        """
        super().__init__(line, col)
        self.id = id
        self.values = values


class ArrayDecl(DeclLoc):
    """
    Represents array variable declaration using keyword array
    """

    __slots__ = ["col", "id", "line", "size", "type_", "values"]

    def __init__(
        self,
        id: str,
        type_: str,
        size: int,
        values: list[AllowedValueDecl],
        line: Maybe[int] = Nothing,
        col: Maybe[int] = Nothing,
    ) -> None:
        """
        Initialize ArrayDecl object

        Args:
            id (str): Variable name
            type_ (str): Variable type
            size (int): Array size
            values (list[AllowedValueDecl]): Initial variable values
            line (Maybe[int], optional): Possible line number of variable declaration. Defaults to Nothing
            col (Maybe[int], optional): Possible character position in the line of variable declaration. Defaults to Nothing
        """
        super().__init__(line, col)
        self.id = id
        self.type_ = type_
        self.size = size
        self.values = values

    @staticmethod
    def array_decl(
        id: str,
        type_: str,
        size: int,
        values: list[AllowedValueDecl],
        line: Maybe[int] = Nothing,
        col: Maybe[int] = Nothing,
    ) -> Result["ArrayDecl", Error]:
        """
        Returns an ArrayDecl object if the size of the list is 1 or greater and if init has a length of size, error otherwise

        Args:
            id (str): Variable name
            type_ (str): Variable type
            size (int): Array size
            values (list[AllowedValueDecl]): Initial variable values
            line (Maybe[int], optional): Possible line number of variable declaration. Defaults to Nothing
            col (Maybe[int], optional): Possible character position in the line of variable declaration. Defaults to Nothing
        """

        if len(values) != size or size < 1:
            return Failure(StateArraySizeError(id, line, col, size, len(values)))
        return Success(ArrayDecl(id, type_, size, values, line, col))


class VarDecl(DeclLoc):
    """
    Represents variable declaration using keyword var
    """

    __slots__ = ["col", "id", "line", "type_", "init_value", "allowed_values"]

    def __init__(
        self,
        id: str,
        type_: str,
        allowed_values: list[AllowedValueDecl],
        line: Maybe[int] = Nothing,
        col: Maybe[int] = Nothing,
    ) -> None:
        """
        Initialize VarDecl object

        Args:
            id (str): Variable name
            type_ (str): Variable type
            allowed_values (list[AllowedValueDecl]): Variable values that this value can take on
            line (Maybe[int], optional): Possible line number of variable declaration. Defaults to Nothing
            col (Maybe[int], optional): Possible character position in the line of variable declaration. Defaults to Nothing
        """
        super().__init__(line, col)
        self.id = id
        self.type_ = type_
        self.allowed_values = allowed_values
        self.init_value: Maybe[AllowedValueDecl] = Nothing

    @staticmethod
    def var_decl(
        id: str,
        type_: str,
        allowed_values: list[AllowedValueDecl],
        line: Maybe[int] = Nothing,
        col: Maybe[int] = Nothing,
    ) -> "VarDecl":
        """
        Returns a VarDecl object if the length of list of values is 0 or if init is contained in the list of values, error otherwise

        Args:
            id (str): Variable name
            type_ (str): Variable type
            values (list[AllowedValueDecl]): Variable values
            line (Maybe[int], optional): Possible line number of variable declaration. Defaults to Nothing
            col (Maybe[int], optional): Possible character position in the line of variable declaration. Defaults to Nothing
        """
        return VarDecl(id, type_, allowed_values, line, col)


class TypeWithDeclLoc:
    """
    Stores type related to variable in stored location
    """

    __slots__ = ["decl_loc", "type_"]

    def __init__(self, type_: str, decl_loc: DeclLoc) -> None:
        """
        Initialize TypeWithDeclLoc object

        Args:
            type_ (str): Type of the variable
            decl_loc (DeclLoc): Location of variable
        """
        self.type_ = type_
        self.decl_loc = decl_loc


class StateBuilder:
    """
    Store variable information
    """

    __slots__ = ["_arrays", "_consts", "_enums", "_vars"]

    def __init__(self) -> None:
        """
        Initialize StateBuilder object
        """
        self._consts: list[ConstDecl] = []
        self._enums: list[EnumDecl] = []
        self._vars: list[VarDecl] = []
        self._arrays: list[ArrayDecl] = []

    def with_enum_type_decl(self, enum_decl: EnumDecl) -> "StateBuilder":
        """
        Add to list of enum variables

        Args:
            enum_decl (EnumDecl): variable to add to list
        """
        self._enums.append(enum_decl)
        return self

    def with_const_decl(self, const_decl: ConstDecl) -> "StateBuilder":
        """
        Add to list of const variables

        Args:
            const_decl (ConstDecl): variable to add to list
        """
        self._consts.append(const_decl)
        return self

    def with_array_decl(self, array_decl: ArrayDecl) -> "StateBuilder":
        """
        Add to list of array variables

        Args:
            array_decl (ArrayDecl): variable to add to list
        """
        self._arrays.append(array_decl)
        return self

    def with_var_decl(self, var_decl: VarDecl) -> "StateBuilder":
        """
        Add to list of var variables

        Args:
            var_decl (VarDecl): variable to add to list
        """
        self._vars.append(var_decl)
        return self

    def build(self, *, errors: list[Error] | None = None) -> Result["State", Error]:
        """
        Create a State object with the given lists of variables stored within itself
        """
        state = State(self._consts, self._enums, self._vars, self._arrays)
        return state.type_check(errors=errors)


class State:
    """
    Verifies variable declaration integrity
    Contains interface method used to interact with code outside of variable declaration checking functionality
    """

    __slots__ = [
        "_arrays",
        "_consts",
        "_enums",
        "_id2type",
        "_str2enum",
        "_str2var",
        "_str2const",
        "_vars",
    ]

    class _Listener(StateListener):
        """
        Adds variables to lists stored in StateBuilder object
        """

        __slots__ = ["errors", "state_builder"]

        def __init__(self, errors: list[Error] | None = None) -> None:
            """
            Initialize _Listener object
            """
            super().__init__()
            self.errors = errors
            self.state_builder: Result[StateBuilder, Error] = Success(StateBuilder())

        @staticmethod
        def _get_id(id_node: TerminalNodeImpl) -> str:
            """
            Return ID of given node

            Args:
                id_node (TerminalNodeImpl): Node to get ID from
            """
            id: str = antlr_get_text(id_node)
            return id

        @staticmethod
        def _get_value_decl(id_node: TerminalNodeImpl) -> AllowedValueDecl:
            """
            Return the value of the variable declaration

            Args:
                id_node (TerminalNodeImpl): Node to get value from
            """
            id: str = antlr_get_text(id_node)
            symbol: Token = id_node.getSymbol()
            return AllowedValueDecl(id, Some(symbol.line), Some(symbol.column))

        @staticmethod
        def _get_values(
            ctx: Maybe[StateParser.Id_setContext],
        ) -> list[AllowedValueDecl]:
            """
            Return values from a list of nodes

            Args:
                ctx (Maybe[StateParser.Id_setContext]): Node that contains a list of children to get values from
            """

            def get_value_decls(
                ctx: StateParser.Id_setContext,
            ) -> list[AllowedValueDecl]:
                return [
                    State._Listener._get_value_decl(i)
                    for i in antlr_get_terminal_children(ctx)
                ]

            init_list: list[AllowedValueDecl] = []
            result: list[AllowedValueDecl] = ctx.bind_optional(
                get_value_decls
            ).or_else_call(lambda: init_list)
            return result

        def exitEnum_type_decl(self, ctx: StateParser.Enum_type_declContext) -> None:
            """
            Add new enum variable to the list stored in StateBuilder object

            Args:
                ctx (StateParser.Enum_type_declContext): Enum variable to add
            """

            def get_enum_type_decl() -> EnumDecl:
                node = antlr_get_terminal_node_impl(ctx.ID())  # type: ignore[no-untyped-call]
                symbol: Token = node.getSymbol()
                id: str = State._Listener._get_id(node)
                id_line = Some(symbol.line)
                id_col = Some(symbol.column)

                values: list[AllowedValueDecl] = State._Listener._get_values(
                    antlr_get_id_set_context(ctx.id_set()),  # type: ignore[no-untyped-call]
                )

                return EnumDecl(id, values, id_line, id_col)

            self.state_builder = self.state_builder.map(
                lambda builder: builder.with_enum_type_decl(get_enum_type_decl())
            )

        def exitConst_var_decl(self, ctx: StateParser.Const_var_declContext) -> None:
            """
            Add new const variable to the list stored in StateBuilder object

            Args:
                ctx (StateParser.Const_var_declContext): Const variable to add
            """

            def get_const_var_decl() -> ConstDecl:
                node = antlr_get_terminal_node_impl(ctx.ID())  # type: ignore[no-untyped-call]
                symbol: Token = node.getSymbol()
                id = State._Listener._get_id(node)
                id_line = Some(symbol.line)
                id_col = Some(symbol.column)

                type_: str = antlr_get_type_from_type_context(ctx)

                return ConstDecl(id, type_, id_line, id_col)

            self.state_builder = self.state_builder.map(
                lambda builder: builder.with_const_decl(get_const_var_decl())
            )

        def exitVar_decl(self, ctx: StateParser.Var_declContext) -> None:
            """
            Add new var variable to the list stored in StateBuilder object

            Args:
                ctx (StateParser.Var_declContext): Var variable to add
            """

            def get_var_decl(builder: StateBuilder) -> StateBuilder:
                node = antlr_get_terminal_node_impl(ctx.ID())  # type: ignore[no-untyped-call]
                symbol = node.getSymbol()

                id = State._Listener._get_id(node)
                id_line = Some(symbol.line)
                id_col = Some(symbol.column)

                type_ = antlr_get_type_from_type_context(ctx)

                allowed_values = State._Listener._get_values(
                    antlr_get_id_set_context(ctx.id_set())  # type: ignore[no-untyped-call]
                )

                var_decl = VarDecl(
                    id,
                    type_,
                    allowed_values,
                    id_line,
                    id_col,
                )

                return builder.with_var_decl(var_decl)

            self.state_builder = self.state_builder.map(get_var_decl)

        def exitArray_decl(self, ctx: StateParser.Array_declContext) -> None:
            """
            Add new array variable to the list stored in StateBuilder object

            Args:
                ctx (StateParser.Array_declContext): Array variable to add
            """

            def get_array_decl(builder: StateBuilder) -> StateBuilder:
                node = antlr_get_terminal_node_impl(ctx.ID(0))
                symbol: Token = node.getSymbol()
                id: str = State._Listener._get_id(node)
                id_line = Some(symbol.line)
                id_col = Some(symbol.column)

                type_: str = antlr_get_type_from_type_context(ctx)

                number_node: TerminalNode = antlr_get_terminal_node_impl(ctx.ID(1))
                try:
                    size = int(antlr_get_text(number_node))
                except ValueError as exc:
                    if self.errors is None:
                        raise
                    error = StateAntlrWalkerError(str(exc))
                    size_token = number_node.getSymbol()
                    error.location = SourceLocation(
                        size_token.line, size_token.column + 1
                    )
                    self.errors.append(error)
                    return builder

                array_decl = ArrayDecl(id, type_, size, [], id_line, id_col)
                return builder.with_array_decl(array_decl)

            self.state_builder = self.state_builder.map(get_array_decl)

    def __init__(
        self,
        consts: list[ConstDecl],
        enums: list[EnumDecl],
        vars: list[VarDecl],
        arrays: list[ArrayDecl],
    ) -> None:
        """
        Initialize State object

        Args:
            consts (list[ConstDecl]): List containing const variable declarations
            enums (list[EnumDecl]): List containing enum variable declarations
            vars (list[VarDecl]): List containing var variable declarations
            arrays (list[ArrayDecl]): List containing array variable declarations
        """
        self._consts = consts
        self._enums = enums
        self._id2type: Maybe[dict[str, TypeWithDeclLoc]] = Nothing
        self._str2var: Maybe[dict[str, VarDecl]] = Nothing
        self._str2enum: Maybe[dict[str, EnumDecl]] = Nothing
        self._str2const: Maybe[dict[str, ConstDecl]] = Nothing
        self._vars = vars
        self._arrays = arrays

    @staticmethod
    def _enums_to_str(enums: list[EnumDecl]) -> str:
        """
        Return string representation of list of EnumDecl objects

        Args:
            enums (list[EnumDecl]): List of EnumDecl objects to convert to string
        """
        state_str = ""
        for enum in enums:
            state_str += "enum " + enum.id + " {"
            for vals in range(len(enum.values)):
                if vals == 0:
                    state_str += enum.values[vals].value
                    continue
                state_str += " " + enum.values[vals].value
            state_str += "}\n"
        return state_str

    @staticmethod
    def _arrays_to_str(arrays: list[ArrayDecl]) -> str:
        """
        Return string representation of list of ArrayDecl objects

        Args:
            arrays (list[ArrayDecl]): List of ArrayDecl objects to convert to string
        """
        state_str = ""
        for array in arrays:
            state_str += (
                "array "
                + array.id
                + " "
                + array.type_
                + "["
                + str(array.size)
                + "] = \n[\n"
                + ": "
            )
            for val in array.values:
                state_str += "  " + val.value + "\n"
            state_str += "]\n"
        return state_str

    @staticmethod
    def _consts_to_str(consts: list[ConstDecl]) -> str:
        """
        Return string representation of list of ConstDecl objects

        Args:
            consts (list[ConstDecl]): List of ConstDecl objects to convert to string
        """
        state_str = ""
        for const in consts:
            state_str += "const " + const.id + ": " + const.type_ + "\n"
        return state_str

    @staticmethod
    def _vars_to_str(vars: list[VarDecl]) -> str:
        """
        Return string representation of list of VarDecl objects

        Args:
            vars (list[VarDecl]): List of VarDecl objects to convert to string
        """
        state_str = ""
        for var in vars:
            state_str += "var " + var.id + " : " + var.type_ + "\n"
        return state_str

    def __str__(self) -> str:
        """
        Return string representation of State object
        """
        state_str = ""
        state_str += State._enums_to_str(self._enums)
        state_str += State._consts_to_str(self._consts)
        state_str += State._vars_to_str(self._vars)
        state_str += State._arrays_to_str(self._arrays)
        return state_str

    @property
    def consts(self) -> tuple[ConstDecl, ...]:
        return tuple(self._consts)

    @property
    def enums(self) -> tuple[EnumDecl, ...]:
        return tuple(self._enums)

    def is_variable(self, variable: str) -> bool:
        return self._str2var.map(lambda d: variable in d).value_or(False)

    def is_enum(self, variable: str) -> bool:
        return self._str2enum.map(lambda d: variable in d).value_or(False)

    def is_constant(self, variable: str) -> bool:
        return self._str2const.map(lambda d: variable in d).value_or(False)

    def is_defined(self, id: str) -> bool:
        """
        Determines if a variable is defined or not

        Args:
            id (str): Name of variable to check
        """
        # requires
        assert self._id2type != Nothing

        defined: bool = is_successful(self.get_type(id))
        return defined

    def get_type(self, id: str) -> Result[str, Error]:
        """
        Retrieve the type of the variable given the variable name

        Args:
            id (str): Name of the variable
        """

        def _lookup(id2type: dict[str, TypeWithDeclLoc]) -> Result[str, Error]:
            if id in id2type:
                return Success(id2type[id].type_)
            return typechecking.get_type_literal(id)

        return maybe_to_result(self._id2type, Error()).bind(_lookup)  # pyright: ignore[reportUnknownMemberType]

    def type_check(
        self, *, errors: list[Error] | None = None
    ) -> Result["State", Error]:
        """
        Run the given State object through various tests to make sure all variable declarations are type safe
        """
        self._id2type = Some({})
        self._str2var = Some({})
        self._str2enum = Some({})
        self._str2const = Some({})
        first_error = len(errors) if errors is not None else 0
        for error in chain(
            self._build_id_2_type_enums(),
            self._build_id_2_type_consts(),
            self._build_id_2_type_vars(),
            self._build_id_2_type_arrays(),
            self._type_check_consts(),
            self._type_check_vars(),
            self._type_check_arrays(),
        ):
            if errors is None:
                return Failure(error)
            errors.append(error)
        if errors is not None and len(errors) > first_error:
            return Failure(errors[first_error])
        return Success(self)

    def name_is_var(self, name: str) -> bool:
        """
        Returns True if the name passed in is the name of a variable in the state, false otherwise
        """
        for var in self._vars:
            if var.id == name:
                return True
        return False

    def set_variable_value(
        self,
        name: str,
        value: str,
        line: Maybe[int] = Nothing,
        col: Maybe[int] = Nothing,
    ) -> Result[None, Error]:
        for var in self._vars:
            if var.id == name:
                result: Result[None, Error] = (
                    self.get_type(value)
                    .bind(lambda rtype: typechecking.get_type_assign(var.type_, rtype))  # pyright: ignore[reportUnknownMemberType]
                    .map(lambda _: None)
                )

                if not_(is_successful)(result):
                    return result

                if var.allowed_values and not any(
                    av.value == value for av in var.allowed_values
                ):
                    return Failure(StartExpressionDisallowedAssignemntError(name))

                var.init_value = Some(AllowedValueDecl(value, line, col))
                return Success(None)

        return Failure(ExpressionParseError(name))

    def set_const_value(
        self,
        name: str,
        value: str,
        line: Maybe[int] = Nothing,
        col: Maybe[int] = Nothing,
    ) -> Result[None, Error]:
        for const in self.consts:
            if const.id == name:
                result: Result[None, Error] = (
                    self.get_type(value)
                    .bind(  # pyright: ignore[reportUnknownMemberType]
                        lambda rtype: typechecking.get_type_assign(const.type_, rtype)
                    )
                    .map(lambda _: None)
                )

                if not_(is_successful)(result):
                    return result

                const.init = Some(AllowedValueDecl(value, line, col))
                return Success(None)

        return Failure(ExpressionParseError(name))

    def set_array_value(
        self,
        name: str,
        values: list[str],
        line: Maybe[int] = Nothing,
        col: Maybe[int] = Nothing,
    ) -> Result[None, Error]:
        for array in self._arrays:
            if array.id == name:
                if len(values) != array.size:
                    return Failure(
                        StateArraySizeError(name, line, col, array.size, len(values))
                    )

                for value in values:
                    result: Result[None, Error] = (
                        self.get_type(value)
                        .bind(  # pyright: ignore[reportUnknownMemberType]
                            lambda rtype: typechecking.get_type_assign(
                                array.type_, rtype
                            )
                        )
                        .map(lambda _: None)
                    )
                    if not_(is_successful)(result):
                        return result

                array.values = [AllowedValueDecl(v, line, col) for v in values]
                return Success(None)

        return Failure(ExpressionParseError(name))

    def assert_all_values_set(self) -> Result[None, Error]:
        for var in self._vars:
            if not isinstance(var.init_value, Some):
                return Failure(UnassignedVariableError(var.id))

        for const in self._consts:
            if not isinstance(const.init, Some):
                return Failure(UnassignedConstError(const.id))

        for array in self._arrays:
            if not array.values:
                return Failure(UnassignedArrayError(array.id))
            if len(array.values) != array.size:
                return Failure(
                    StateArraySizeError(
                        array.id, array.line, array.col, array.size, len(array.values)
                    )
                )
        return Success(None)

    @property
    def vars(self) -> tuple[VarDecl, ...]:
        return tuple(self._vars)

    @property
    def arrays(self) -> tuple[ArrayDecl, ...]:
        return tuple(self._arrays)

    def _build_id_2_type_consts(self) -> Iterator[Error]:
        """
        Adds const variables into id2type dictionary
        Verifies there are no two variables with the same name being declared twice
        """

        id2type = self._id2type.unwrap()
        str2const = self._str2const.unwrap()
        for const_decl in self._consts:
            if const_decl.id in id2type:
                first = id2type[const_decl.id].decl_loc
                yield StateMultipleDefinitionError(
                    const_decl.id,
                    const_decl.line,
                    const_decl.col,
                    first.line,
                    first.col,
                )
                continue
            id2type[const_decl.id] = TypeWithDeclLoc(const_decl.type_, const_decl)
            str2const[const_decl.id] = const_decl

    def _build_id_2_type_enums(self) -> Iterator[Error]:
        """
        Adds enum variables into id2type dictionary
        Verifies there are no two variables with the same name being declared twice

        Args:
            state (State): State object to modify
        """
        # requires
        assert self._id2type != Nothing

        for i in self._enums:
            result = self._build_id_2_type_enum(i)
            if not_(is_successful)(result):
                yield result.failure()

    def _build_id_2_type_vars(self) -> Iterator[Error]:
        """
        Adds var variables into id2type dictionary
        Verifies there are no two variables with the same name being declared twice

        Args:
            state (State): State object to modify
        """
        # requires
        assert self._id2type != Nothing

        for i in self._vars:
            result = self._build_id_2_type_var(i)
            if not_(is_successful)(result):
                yield result.failure()

    def _build_id_2_type_arrays(self) -> Iterator[Error]:
        """
        Adds array variables into id2type dictionary
        Verifies there are no two variables with the same name being declared twice

        Args:
            state (State): State object to modify
        """
        # requires
        assert self._id2type != Nothing

        for i in self._arrays:
            result = self._build_id_2_type_array(i)
            if not_(is_successful)(result):
                yield result.failure()

    def _type_check_assigns(
        self, ltype: str, values: Iterable[AllowedValueDecl]
    ) -> Result[None, Error]:
        """
        Verify all values are of the same type of variable declaration

        Args:
            state (State): State object to retrieve initial type
            ltype (str): Type values should be
            values (Iterable[AllowedValueDecl]): List of values
        """
        for i in values:
            result: Result[str, Error] = self.get_type(i.value).bind(  # pyright: ignore[reportUnknownMemberType]
                lambda rtype: typechecking.get_type_assign(ltype, rtype)
            )
            if not_(is_successful)(result):
                return cast(Result[None, Error], result)
        return Success(None)

    def _type_check_consts(self) -> Iterator[Error]:
        """
        Verify const variable declarations are type safe

        Args:
            state (State): State object to retrieve initial type
        """
        for const_decl in self._str2const.unwrap().values():
            values = const_decl.init.map(lambda v: [v]).value_or([])
            result = self._type_check_assigns(const_decl.type_, values)
            if not_(is_successful)(result):
                yield result.failure()

    def _type_check_vars(self) -> Iterator[Error]:
        """
        Verify vars variable declarations are type safe

        Args:
            state (State): State object to retrieve initial type
        """
        for var_decl in self._str2var.unwrap().values():
            values = var_decl.allowed_values
            result = self._type_check_assigns(var_decl.type_, values)
            if not_(is_successful)(result):
                yield result.failure()

    def _type_check_arrays(self) -> Iterator[Error]:
        """
        Verify array variable declarations are type safe

        Args:
            state (State): State object to retrieve initial type
        """
        id2type = self._id2type.unwrap()
        for array_decl in self._arrays:
            if id2type[array_decl.id].decl_loc is not array_decl:
                continue
            values = array_decl.values
            result = self._type_check_assigns(array_decl.type_, values)
            if not_(is_successful)(result):
                yield result.failure()

    def _build_id_2_type_enum(self, enum_decl: EnumDecl) -> Result[None, Error]:
        """
        Ensures that enum variable declarations do not use previously declared variable names

        Args:
            enum_decl (EnumDecl): Enum variable declaration to check
        """

        def _find(
            id2type: dict[str, TypeWithDeclLoc], str2enum: dict[str, EnumDecl]
        ) -> Result[None, Error]:
            if enum_decl.id in id2type:
                first = id2type[enum_decl.id].decl_loc
                return Failure(
                    StateMultipleDefinitionError(
                        enum_decl.id,
                        enum_decl.line,
                        enum_decl.col,
                        first.line,
                        first.col,
                    )
                )
            id2type[enum_decl.id] = TypeWithDeclLoc(typechecking.ENUM, enum_decl)

            for v in enum_decl.values:
                if v.value in id2type:
                    first = id2type[v.value].decl_loc
                    return Failure(
                        StateMultipleDefinitionError(
                            v.value, v.line, v.col, first.line, first.col
                        )
                    )
                id2type[v.value] = TypeWithDeclLoc(enum_decl.id, v)
                str2enum[v.value] = enum_decl

            return Success(None)

        return maybe_to_result(self._id2type, Error()).bind(  # pyright: ignore[reportUnknownMemberType]
            lambda id2type: maybe_to_result(self._str2enum, Error()).bind(  # pyright: ignore[reportUnknownMemberType]
                lambda str2enum: _find(id2type, str2enum)
            )
        )

    def _build_id_2_type_var(self, var_decl: VarDecl) -> Result[None, Error]:
        """
        Ensures that var variable declarations do not use previously declared variable names

        Args:
            VarDecl (VarDecl): Var variable declaration to check
        """

        def _find(
            id2type: dict[str, TypeWithDeclLoc], str2var: dict[str, VarDecl]
        ) -> Result[None, Error]:
            if var_decl.id in id2type:
                first = (id2type[var_decl.id]).decl_loc
                return Failure(
                    StateMultipleDefinitionError(
                        var_decl.id, var_decl.line, var_decl.col, first.line, first.col
                    )
                )
            id2type[var_decl.id] = TypeWithDeclLoc(var_decl.type_, var_decl)
            str2var[var_decl.id] = var_decl
            return Success(None)

        return maybe_to_result(self._id2type, Error()).bind(  # pyright: ignore[reportUnknownMemberType]
            lambda id2type: maybe_to_result(self._str2var, Error()).bind(  # pyright: ignore[reportUnknownMemberType]
                lambda str2var: _find(id2type, str2var)
            )
        )

    def _build_id_2_type_array(self, array_decl: ArrayDecl) -> Result[None, Error]:
        """
        Ensures that array variable declarations do not use previously declared variable names

        Args:
            array_decl (ArrayDecl): Array variable declaration to check
        """
        result = cast(
            "Result[dict[str, TypeWithDeclLoc], Error]",
            maybe_to_result(self._id2type, NotInitializedError("_id2type")),
        )

        def insert(id2type: dict[str, TypeWithDeclLoc]) -> Result[None, Error]:
            if array_decl.id in id2type:
                first = id2type[array_decl.id].decl_loc
                return Failure(
                    StateMultipleDefinitionError(
                        array_decl.id,
                        array_decl.line,
                        array_decl.col,
                        first.line,
                        first.col,
                    )
                )
            id2type[array_decl.id] = TypeWithDeclLoc(array_decl.type_, array_decl)
            return Success(None)

        return result.bind(insert)  # pyright: ignore[reportUnknownMemberType]

    @staticmethod
    def from_str(state_def: str) -> Result["State", Error]:
        """
        Interface method used to interact with code outside of the variable declaration checking functionality

        state_def (str): String that contains varaible declarations
        """
        result: Result[State, Error] = flow(
            state_def,
            _get_parser,
            bind_result(_parse_state),
            bind_result(State._from_str),
        )
        return result

    @staticmethod
    def from_mmd_str(
        state_def: str, *, errors: list[Error] | None = None
    ) -> Result["State", Error]:
        def build_state(
            context: StateMmdParser.StateFileContext,
        ) -> Result[State, Error]:
            return State._from_str(context, errors=errors)

        return flow(
            state_def,
            _get_mmd_parser,
            bind_result(_parse_mmd_state),
            bind_result(build_state),
        )

    @staticmethod
    def _from_str(
        context: StateParser.StateFileContext | StateMmdParser.StateFileContext,
        *,
        errors: list[Error] | None = None,
    ) -> Result["State", Error]:
        """
        Return a State object from a valid tree, error otherwise

        Args:
            context (StateParser.StateFileContext): Tree to walk through
        """

        @safe
        def walk_tree() -> State._Listener:
            walker: ParseTreeWalker = ParseTreeWalker.DEFAULT
            listener = State._Listener(errors)
            walker.walk(listener, context)
            return listener

        first_error = len(errors) if errors is not None else 0
        listner_result: Result[State._Listener, Error] = walk_tree().alt(
            lambda exc: StateAntlrWalkerError(str(exc))
        )
        result = listner_result.bind(  # pyright: ignore[reportUnknownMemberType]
            lambda listener: listener.state_builder.bind(  # pyright: ignore[reportArgumentType, reportUnknownMemberType]
                lambda builder: builder.build(errors=errors)
            )
        )
        if errors is not None and len(errors) > first_error:
            return Failure(errors[first_error])
        return result
