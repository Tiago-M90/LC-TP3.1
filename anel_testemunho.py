import marimo

__generated_with = "0.26.0"
app = marimo.App()


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    # Trabalho Prático 3 — Exercício 1

    ## Exclusão mútua num anel com testemunho

    ### Introdução

    Neste trabalho pretende-se verificar formalmente a segurança de um protocolo
    de exclusão mútua distribuída, no qual N processos estão organizados num anel
    e fazem circular um testemunho (*token*).

    Um processo apenas pode entrar na secção crítica quando possui o testemunho.
    Ao sair, entrega-o ao processo seguinte do anel.

    O objetivo consiste em verificar se é possível atingir um estado em que dois
    ou mais processos estejam simultaneamente na secção crítica.

    O trabalho encontra-se organizado em cinco etapas:

    1. Construção do SFOTS proposicional.
    2. Análise das limitações da k-indução.
    3. Verificação de segurança através do PDR e do algoritmo de interpolantes
       e invariantes.
    4. Análise da variante com regeneração do testemunho.
    5. Comparação experimental dos algoritmos, incluindo o Spacer.

    A implementação segue o enunciado e os materiais disponibilizados pelo docente
    no [repositório da disciplina](https://github.com/jmvalenca/LC).

    As componentes desenvolvidas com auxílio da LLM são identificadas no código
    e nas respetivas secções do relatório.
    """)


@app.cell
def _():
    import marimo as mo

    return (mo,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## 1. Construção do SFOTS proposicional

    ### 1.1. Formulação matemática

    O sistema é representado por um SFOTS (*Safety First Order Transition System*):

    $$
    \Sigma = \langle X,I,T,E\rangle
    $$

    Consideramos $N\geq 2$ processos, numerados de $0$ a $N-1$.
    O sucessor de cada processo $i$ é dado por:

    $$
    s(i)=(i+1)\bmod N
    $$

    #### Variáveis de estado

    Cada processo $i$ é representado por três variáveis booleanas:

    | Variável | Significado |
    |---|---|
    | $w_i$ | O processo está à espera de entrar na secção crítica. |
    | $c_i$ | O processo está na secção crítica. |
    | $t_i$ | O processo possui o testemunho. |

    Um processo está inativo quando $\neg w_i\land\neg c_i$.

    O vetor de estado é constituído por $3N$ variáveis:

    $$
    X=(w_0,\ldots,w_{N-1},
    c_0,\ldots,c_{N-1},
    t_0,\ldots,t_{N-1})
    $$

    O vetor $X'$ contém os clones das variáveis de $X$ e representa o estado
    seguinte.

    #### Estado inicial

    Inicialmente, todos os processos estão inativos e apenas o processo 0
    possui o testemunho.

    $$
    I(X)\equiv
    \bigwedge_{i=0}^{N-1}(\neg w_i\land\neg c_i)
    \land t_0
    \land\bigwedge_{i=1}^{N-1}\neg t_i
    $$

    #### Relação de transição

    Em cada transição é executada uma única regra por um processo.
    Todas as variáveis não modificadas pela regra mantêm o seu valor.

    Para um conjunto $M$ de variáveis modificadas, definimos:

    $$
    \operatorname{Pres}(M)\equiv
    \bigwedge_{v\in X\setminus M}(v'=v)
    $$

    As quatro regras do protocolo são:

    **Pedir**

    $$
    T_{\mathrm{pedir},i}\equiv
    \neg w_i\land\neg c_i
    \land w'_i
    \land\operatorname{Pres}(\{w_i\})
    $$

    **Entrar**

    $$
    T_{\mathrm{entrar},i}\equiv
    w_i\land t_i
    \land\neg w'_i\land c'_i
    \land\operatorname{Pres}(\{w_i,c_i\})
    $$

    **Sair**

    $$
    T_{\mathrm{sair},i}\equiv
    c_i\land\neg c'_i
    \land\neg t'_i\land t'_{s(i)}
    \land\operatorname{Pres}(\{c_i,t_i,t_{s(i)}\})
    $$

    **Passar**

    $$
    T_{\mathrm{passar},i}\equiv
    \neg w_i\land\neg c_i\land t_i
    \land\neg t'_i\land t'_{s(i)}
    \land\operatorname{Pres}(\{t_i,t_{s(i)}\})
    $$

    A relação de transição global é a disjunção das regras de todos os processos:

    $$
    T(X,X')\equiv
    \bigvee_{i=0}^{N-1}
    \left(
    T_{\mathrm{pedir},i}\lor
    T_{\mathrm{entrar},i}\lor
    T_{\mathrm{sair},i}\lor
    T_{\mathrm{passar},i}
    \right)
    $$

    #### Variante com regeneração

    A variante estudada na quarta alínea acrescenta a regra:

    $$
    T_{\mathrm{regenerar},i}\equiv
    w_i\land\neg t_i\land t'_i
    \land\operatorname{Pres}(\{t_i\})
    $$

    Neste caso, a relação de transição passa a ser:

    $$
    T_{\mathrm{reg}}(X,X')\equiv
    T(X,X')\lor
    \bigvee_{i=0}^{N-1}T_{\mathrm{regenerar},i}
    $$

    #### Predicado de erro

    Um estado de erro ocorre quando pelo menos dois processos distintos
    estão simultaneamente na secção crítica:

    $$
    E(X)\equiv
    \bigvee_{0\leq i<j<N}(c_i\land c_j)
    $$

    A propriedade de segurança que pretendemos verificar é:

    $$
    P(X)\equiv\neg E(X)
    $$

    Não são acrescentadas restrições de unicidade do testemunho ou outros
    invariantes à relação de transição. Essas propriedades devem resultar
    do comportamento do sistema e não ser impostas antecipadamente.

    *Formulação elaborada com auxílio da LLM (ChatGPT), seguindo o enunciado
    e a metodologia dos Capítulos 3 e 4 da disciplina.*
    """)


@app.cell
def _():
    # Importações propostas pela LLM (ChatGPT).

    from z3 import Bool, And, Or, Not, substitute

    return And, Bool, Not, Or, substitute


@app.cell
def _(And, Bool, substitute):
    # Código gerado pela LLM (ChatGPT).

    def preservar(X, Xp, modificadas):
        """Preserva as variáveis não modificadas pela transição."""
        return And([
            vp == v
            for v, vp in zip(X, Xp)
            if v not in modificadas
        ])


    def clone(S, etiqueta):
        """Cria um vetor de clones das variáveis de estado."""
        return [
            Bool(f"{v}_{etiqueta}")
            for v in S["X"]
        ]


    def instanciar(formula, origem, destino):
        """Substitui simultaneamente as variáveis de uma fórmula."""
        if len(origem) != len(destino):
            raise ValueError("Os vetores devem ter a mesma dimensão.")

        return substitute(formula, *zip(origem, destino))

    return clone, instanciar, preservar


@app.cell
def _(And, Bool, Not, Or, preservar):
    # Código gerado pela LLM (ChatGPT), seguindo as regras do enunciado.

    def anel(N, regenera=False):
        """Constrói o SFOTS proposicional de um anel com N processos."""

        if N < 2:
            raise ValueError("O anel deve ter pelo menos dois processos.")

        # Variáveis de estado
        w = [Bool(f"w_{i}") for i in range(N)]
        c = [Bool(f"c_{i}") for i in range(N)]
        t = [Bool(f"t_{i}") for i in range(N)]

        X = w + c + t
        Xp = [Bool(f"{v}'") for v in X]

        wp = Xp[:N]
        cp = Xp[N:2*N]
        tp = Xp[2*N:]

        # Estado inicial
        I = And(
            And([Not(w[i]) for i in range(N)]),
            And([Not(c[i]) for i in range(N)]),
            t[0],
            And([Not(t[i]) for i in range(1, N)])
        )

        # Predicado de erro
        E = Or([
            And(c[i], c[j])
            for i in range(N)
            for j in range(i + 1, N)
        ])

        # Transições individuais
        regras = {}

        for i in range(N):
            j = (i + 1) % N
            inativo = And(Not(w[i]), Not(c[i]))

            # Pedir
            regras["pedir", i] = And(
                inativo,
                wp[i],
                preservar(X, Xp, {w[i]})
            )

            # Entrar
            regras["entrar", i] = And(
                w[i],
                t[i],
                Not(wp[i]),
                cp[i],
                preservar(X, Xp, {w[i], c[i]})
            )

            # Sair
            regras["sair", i] = And(
                c[i],
                Not(cp[i]),
                Not(tp[i]),
                tp[j],
                preservar(X, Xp, {c[i], t[i], t[j]})
            )

            # Passar
            regras["passar", i] = And(
                inativo,
                t[i],
                Not(tp[i]),
                tp[j],
                preservar(X, Xp, {t[i], t[j]})
            )

            # Regenerar (variante opcional)
            if regenera:
                regras["regenerar", i] = And(
                    w[i],
                    Not(t[i]),
                    tp[i],
                    preservar(X, Xp, {t[i]})
                )

        # Relação de transição global
        T = Or(*regras.values())

        return {
            "N": N,
            "regenera": regenera,
            "w": w,
            "c": c,
            "t": t,
            "X": X,
            "Xp": Xp,
            "I": I,
            "T": T,
            "E": E,
            "regras": regras
        }

    return (anel,)


@app.cell
def _(anel, mo):
    # Código gerado pela LLM (ChatGPT).

    _original = anel(3)
    _regenerado = anel(3, regenera=True)

    mo.md(f"""
    ### 1.2. Construção do modelo

    Exemplo de construção do SFOTS para $N=3$.

    | Característica | Original | Com regeneração |
    |---|---:|---:|
    | Número de processos | {_original["N"]} | {_regenerado["N"]} |
    | Variáveis de estado | {len(_original["X"])} | {len(_regenerado["X"])} |
    | Variáveis clonadas | {len(_original["Xp"])} | {len(_regenerado["Xp"])} |
    | Transições individuais | {len(_original["regras"])} | {len(_regenerado["regras"])} |
    | Valorações possíveis | {2 ** len(_original["X"])} | {2 ** len(_regenerado["X"])} |

    O modelo é parametrizado pelo número de processos e permite ativar
    a regeneração do testemunho sem modificar as quatro regras originais.
    """)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ### 1.3. Validação do SFOTS

    Para validar o modelo simbólico, construímos uma representação operacional
    independente das regras do protocolo, utilizando valores booleanos de Python.

    Para N=3, comparamos as fórmulas Z3 com os comportamentos definidos pela
    representação operacional, considerando todas as valorações possíveis.

    A equivalência entre duas fórmulas A e B é verificada através da
    insatisfazibilidade de:

    $$
    \neg(A\leftrightarrow B)
    $$

    Esta abordagem permite verificar conjuntamente as guardas, os efeitos
    e a preservação das variáveis de cada regra, incluindo estados que não
    são acessíveis a partir do estado inicial.

    Validamos também os predicados I e E, a variante com regeneração e
    a instanciação das fórmulas sobre clones das variáveis de estado.
    """)


@app.cell
def _(And, Not):
    # Código gerado pela LLM (ChatGPT).

    from z3 import Solver, unsat
    from itertools import product
    from collections import deque


    def fixar_estado(X, estado):
        """Predicado que fixa um vetor de variáveis a um estado concreto."""
        return And([
            v if valor else Not(v)
            for v, valor in zip(X, estado)
        ])


    def verificar_equivalencia(A, B, descricao):
        """Verifica se duas fórmulas são logicamente equivalentes."""
        solver = Solver()
        solver.add(A != B)
        resultado = solver.check()

        assert resultado == unsat, f"{descricao}: {resultado}"


    def estado_inicial(N):
        return (False,) * (2*N) + (True,) + (False,) * (N-1)


    def erro_estado(estado, N):
        return sum(estado[N:2*N]) >= 2


    def sucessores(estado, N, regenera=False):
        """Gera os sucessores segundo as regras operacionais do protocolo."""

        def alterar(alteracoes):
            novo = list(estado)
            for pos, valor in alteracoes.items():
                novo[pos] = valor
            return tuple(novo)

        for i in range(N):
            j = (i + 1) % N
            wi, ci, ti = estado[i], estado[N+i], estado[2*N+i]

            if not wi and not ci:
                yield "pedir", i, alterar({i: True})

            if wi and ti:
                yield "entrar", i, alterar({
                    i: False, N+i: True
                })

            if ci:
                yield "sair", i, alterar({
                    N+i: False, 2*N+i: False, 2*N+j: True
                })

            if not wi and not ci and ti:
                yield "passar", i, alterar({
                    2*N+i: False, 2*N+j: True
                })

            if regenera and wi and not ti:
                yield "regenerar", i, alterar({
                    2*N+i: True
                })

    return (
        deque,
        erro_estado,
        estado_inicial,
        fixar_estado,
        product,
        sucessores,
        verificar_equivalencia,
    )


@app.cell
def _(
    And,
    Or,
    anel,
    erro_estado,
    estado_inicial,
    fixar_estado,
    mo,
    product,
    sucessores,
    verificar_equivalencia,
):
    # Código gerado pela LLM (ChatGPT).

    _N = 3
    _original = anel(_N)
    _regenerado = anel(_N, regenera=True)

    _estados = list(product([False, True], repeat=3*_N))

    # Estado inicial e predicado de erro
    _I_esperado = fixar_estado(
        _original["X"], estado_inicial(_N)
    )

    _E_esperado = Or([
        fixar_estado(_original["X"], _e)
        for _e in _estados
        if erro_estado(_e, _N)
    ])

    for _S in (_original, _regenerado):
        verificar_equivalencia(_S["I"], _I_esperado, "Estado inicial")
        verificar_equivalencia(_S["E"], _E_esperado, "Predicado de erro")

    # Construção das relações esperadas através das regras operacionais
    _esperadas = {}

    for _estado in _estados:
        for _regra, _i, _seguinte in sucessores(_estado, _N, True):
            _passo = And(
                fixar_estado(_regenerado["X"], _estado),
                fixar_estado(_regenerado["Xp"], _seguinte)
            )
            _esperadas.setdefault((_regra, _i), []).append(_passo)

    # Validação das duas variantes
    for _S in (_original, _regenerado):
        _chaves = {
            _chave for _chave in _esperadas
            if _S["regenera"] or _chave[0] != "regenerar"
        }

        assert set(_S["regras"]) == _chaves

        for _chave in _chaves:
            verificar_equivalencia(
                _S["regras"][_chave],
                Or(_esperadas[_chave]),
                str(_chave)
            )

        verificar_equivalencia(
            _S["T"],
            Or(*_S["regras"].values()),
            "Relação de transição global"
        )

    mo.md("**Validação do estado inicial, erro e transições: OK**")


@app.cell
def _(
    And,
    Or,
    anel,
    clone,
    estado_inicial,
    fixar_estado,
    instanciar,
    mo,
    sucessores,
    verificar_equivalencia,
):
    # Código gerado pela LLM (ChatGPT).

    _S = anel(2)
    _X0 = clone(_S, "X0")
    _X1 = clone(_S, "X1")

    # Dimensão e distinção dos vetores
    assert len(_X0) == len(_X1) == len(_S["X"])

    _variaveis = _S["X"] + _S["Xp"] + _X0 + _X1
    assert len(set(_variaveis)) == len(_variaveis)

    assert all(
        a.eq(b) for a, b in zip(_X0, clone(_S, "X0"))
    )

    # Instanciação dos predicados e da relação de transição
    _I0 = instanciar(_S["I"], _S["X"], _X0)
    _E0 = instanciar(_S["E"], _S["X"], _X0)

    _T01 = instanciar(
        _S["T"],
        _S["X"] + _S["Xp"],
        _X0 + _X1
    )

    _inicial = estado_inicial(2)
    _A = fixar_estado(_X0, _inicial)

    verificar_equivalencia(_I0, _A, "Instanciação de I")

    verificar_equivalencia(
        _E0, And(_X0[2], _X0[3]), "Instanciação de E"
    )

    # Sucessores do estado inicial nos novos vetores
    _B = Or([
        fixar_estado(_X1, _seguinte)
        for _, _, _seguinte in sucessores(_inicial, 2)
    ])

    verificar_equivalencia(
        And(_A, _T01),
        And(_A, _B),
        "Instanciação de T"
    )

    mo.md("**Validação dos clones e da instanciação: OK**")


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ### 1.4. Exploração independente por BFS

    Para pequenos valores de N, podemos determinar exatamente o conjunto
    dos estados acessíveis através de uma pesquisa em largura (BFS).

    Partindo do estado inicial, são exploradas todas as transições permitidas
    pelas regras operacionais, evitando visitar novamente estados já encontrados.

    O sistema é seguro se nenhum dos estados acessíveis satisfizer o
    predicado de erro.

    Como a BFS explora os estados por distância crescente ao estado inicial,
    permite também determinar o comprimento mínimo de um traço de erro.

    Esta exploração serve de referência independente para os algoritmos de
    verificação utilizados nas alíneas seguintes.

    A abordagem é adequada para pequenas instâncias, mas apresenta limitações
    de escala devido ao crescimento exponencial do espaço de estados,
    cuja dimensão máxima é $2^{3N}$.
    """)


@app.cell
def _(deque, erro_estado, estado_inicial, mo, sucessores):
    # Código gerado pela LLM (ChatGPT).

    def bfs(N, regenera=False):
        """Explora todos os estados acessíveis do protocolo."""
        inicial = estado_inicial(N)
        dist = {inicial: 0}
        fila = deque([inicial])

        while fila:
            atual = fila.popleft()

            for _, _, seguinte in sucessores(atual, N, regenera):
                if seguinte not in dist:
                    dist[seguinte] = dist[atual] + 1
                    fila.append(seguinte)

        erros = {
            estado for estado in dist
            if erro_estado(estado, N)
        }

        return {
            "visitados": set(dist),
            "erros": erros,
            "distancia_erro": min(
                (dist[e] for e in erros), default=None
            )
        }


    _linhas = []

    for _N in (2, 3):
        for _regenera in (False, True):
            _r = bfs(_N, _regenera)

            _linhas.append({
                "N": _N,
                "Regeneração": "Sim" if _regenera else "Não",
                "Estados acessíveis": len(_r["visitados"]),
                "Estados de erro": len(_r["erros"]),
                "Distância mínima ao erro": _r["distancia_erro"],
                "Resultado": "Inseguro" if _r["erros"] else "Seguro"
            })

    mo.ui.table(_linhas, selection=None)
    return (bfs,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## 2. Verificação por k-indução

    ### 2.1. Formulação matemática

    Pretendemos verificar a propriedade de segurança $P(X)\equiv\neg E(X)$
    através da k-indução.

    Consideramos $k+1$ clones do vetor de estado, $X_0,\ldots,X_k$.

    **Caso base**

    Para cada $j=0,\ldots,k-1$, verificamos a insatisfazibilidade de:

    $$
    I(X_0)\land
    \bigwedge_{i=0}^{j-1}T(X_i,X_{i+1})
    \land E(X_j)
    $$

    O caso base verifica que não existem estados de erro acessíveis
    em menos de $k$ transições.

    **Passo indutivo**

    Verificamos a insatisfazibilidade de:

    $$
    \left(
    \bigwedge_{i=0}^{k-1}
    \left(P(X_i)\land T(X_i,X_{i+1})\right)
    \right)
    \land E(X_k)
    $$

    Ao contrário do caso base, o passo indutivo não exige que $X_0$
    seja um estado inicial ou acessível a partir de $I$.

    **Traços simples**

    Para evitar contraexemplos que repetem estados, acrescentamos ao
    passo indutivo a condição:

    $$
    \bigwedge_{0\leq i<j\leq k}(X_i\neq X_j)
    $$

    Dois vetores são distintos quando pelo menos uma das suas
    componentes é diferente.

    A segurança fica demonstrada quando todas as consultas do caso base
    e a consulta do passo indutivo devolvem `unsat`.

    Se apenas o passo indutivo devolver `sat`, a prova falhou para esse
    valor de k, mas isso não significa que o sistema seja inseguro.

    *Formulação elaborada com auxílio da LLM (ChatGPT), seguindo a
    metodologia do TP2 e o notebook
    [cap3_inducao.py](https://github.com/jmvalenca/LC/blob/main/cap3/cap3_inducao.py)
    do docente.*
    """)


@app.cell
def _(Not, Or, clone, instanciar):
    # Código gerado pela LLM (ChatGPT), seguindo a metodologia
    # de cap3_inducao.py do docente.

    import z3


    def k_inducao(S, k):
        """Verifica o caso base e o passo indutivo com traços simples."""

        if k < 1:
            raise ValueError("k deve ser pelo menos 1.")

        X = [clone(S, f"X{i}") for i in range(k + 1)]

        I = instanciar(S["I"], S["X"], X[0])

        E = [
            instanciar(S["E"], S["X"], x)
            for x in X
        ]

        T = [
            instanciar(
                S["T"],
                S["X"] + S["Xp"],
                X[i] + X[i + 1]
            )
            for i in range(k)
        ]

        def extrair(modelo, estados):
            return [
                tuple(
                    z3.is_true(modelo.eval(v, model_completion=True))
                    for v in x
                )
                for x in estados
            ]

        # Caso base
        base = z3.unsat
        contraexemplo_base = None

        for j in range(k):
            solver = z3.Solver()
            solver.add(I, *T[:j], E[j])
            resultado = solver.check()

            if resultado == z3.sat:
                base = z3.sat
                contraexemplo_base = extrair(solver.model(), X[:j + 1])
                break

            if resultado == z3.unknown:
                base = z3.unknown

        # Passo indutivo
        solver = z3.Solver()

        solver.add(
            *T,
            *[Not(E[i]) for i in range(k)],
            E[k]
        )

        # Restrição de traços simples
        for i in range(k + 1):
            for j in range(i + 1, k + 1):
                solver.add(Or([
                    a != b for a, b in zip(X[i], X[j])
                ]))

        passo = solver.check()

        contraexemplo = (
            extrair(solver.model(), X)
            if passo == z3.sat else None
        )

        return {
            "base": str(base),
            "passo": str(passo),
            "contraexemplo_base": contraexemplo_base,
            "contraexemplo": contraexemplo
        }

    return k_inducao, z3


@app.cell
def _(anel, bfs, k_inducao, mo):
    # Código gerado pela LLM (ChatGPT).

    def formatar_estado(estado, N):
        """Representa cada processo pelo triplo (w, c, t)."""
        return " ".join(
            f"({int(estado[i])},{int(estado[N+i])},{int(estado[2*N+i])})"
            for i in range(N)
        )


    _linhas = []
    _tracos = []

    for _N in (2, 3):
        _S = anel(_N)
        _visitados = bfs(_N)["visitados"]

        for _k in range(1, 6):
            _r = k_inducao(_S, _k)
            _cex = _r["contraexemplo"]

            _acessivel = None

            if _cex is not None:
                _acessivel = _cex[0] in _visitados

                assert not _acessivel, "Contraexemplo indutivo acessível."

                _tracos.append(
                    f"**N = {_N}, k = {_k}**\n\n"
                    + "\n\n".join(
                        f"$X_{i}$: `{formatar_estado(e, _N)}`"
                        for i, e in enumerate(_cex)
                    )
                )

            if _r["base"] == "sat":
                _resultado = "Inseguro"
            elif _r["base"] == _r["passo"] == "unsat":
                _resultado = "Provado"
            else:
                _resultado = "Inconclusivo"

            _linhas.append({
                "N": _N,
                "k": _k,
                "Caso base": _r["base"],
                "Passo indutivo": _r["passo"],
                "X0 acessível": (
                    "—" if _acessivel is None
                    else "Sim" if _acessivel else "Não"
                ),
                "Resultado": _resultado
            })

    mo.vstack([
        mo.md("### 2.2. Resultados da k-indução"),
        mo.ui.table(_linhas, selection=None),
        mo.md("""
    ### 2.3. Contraexemplos ao passo indutivo

    Cada estado é apresentado através dos triplos (w, c, t)
    dos processos, por ordem crescente do seu índice.

    A BFS confirma que o primeiro estado de cada contraexemplo
    indutivo encontrado não é acessível a partir de I.
    """),
        mo.md("\n\n---\n\n".join(_tracos))
    ])


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ### 2.4. Discussão dos resultados

    O passo indutivo considera estados que satisfazem a propriedade
    de segurança, mesmo que não sejam acessíveis a partir do estado inicial.

    No protocolo original, as regras de transição preservam conjuntamente
    as seguintes propriedades:

    - Existe exatamente um testemunho.
    - Um processo na secção crítica possui o testemunho.
    - Um processo não está simultaneamente à espera e na secção crítica.

    Estas propriedades verificam-se no estado inicial e são preservadas
    pelas quatro regras do protocolo.

    Em particular, a entrada na secção crítica exige a posse do testemunho,
    enquanto a saída e a passagem transferem o testemunho para o sucessor.

    A propriedade P, por si só, não contém toda esta informação.
    Assim, o passo indutivo pode considerar configurações incompatíveis
    com o comportamento acessível do protocolo.

    A exploração exaustiva por BFS permite confirmar a inacessibilidade
    dos estados iniciais dos contraexemplos indutivos encontrados.

    A utilização de traços simples reduz o espaço de pesquisa, mas não
    elimina necessariamente todos os contraexemplos indutivos.

    A demonstração de segurança por k-indução depende do valor de k
    e da dimensão do sistema. Uma falha do passo indutivo não demonstra
    a insegurança do protocolo.

    As propriedades adicionais identificadas nesta discussão não foram
    introduzidas no modelo nem utilizadas como hipóteses da k-indução.

    *Implementação e análise desenvolvidas com auxílio da LLM (ChatGPT).*
    """)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    #### Resultados obtidos

    Para $N=2$, o caso base devolveu `unsat` para todos os valores de k
    testados. O passo indutivo devolveu `sat` para $k=1,\ldots,4$
    e `unsat` para $k=5$, demonstrando a segurança por 5-indução
    com traços simples.

    Para $N=3$, o caso base devolveu igualmente `unsat`, mas o passo
    indutivo devolveu `sat` para todos os valores de k entre 1 e 5.
    Neste caso, a k-indução não conseguiu demonstrar a segurança.

    A BFS confirmou que os estados iniciais de todos os contraexemplos
    indutivos obtidos são inacessíveis.

    Por exemplo, para $N=2$ e $k=1$, foi obtido o estado:

    $$(0,1,0)\quad(1,0,1)$$

    O processo 0 encontra-se na secção crítica sem possuir o testemunho,
    enquanto o processo 1 está à espera e possui o testemunho.

    O processo 1 pode executar a regra entrar, originando:

    $$(0,1,0)\quad(0,1,1)$$

    Embora exista apenas um testemunho, ambos os processos passam a estar
    na secção crítica. O estado inicial deste contraexemplo é inacessível
    porque, nas execuções do protocolo original, um processo na secção
    crítica possui necessariamente o testemunho.

    Os resultados motivam a utilização de algoritmos capazes de descobrir
    automaticamente invariantes indutivos mais fortes do que P.
    """)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## 3. Verificação de segurança

    ### 3.1. Validação de invariantes indutivos

    Um predicado J permite demonstrar a segurança do SFOTS quando satisfaz
    três condições:

    **Inicialização:** todos os estados iniciais satisfazem J.

    $$I(X)\Rightarrow J(X)$$

    **Preservação:** qualquer transição a partir de um estado que
    satisfaz J conduz a outro estado que satisfaz J.

    $$J(X)\land T(X,X')\Rightarrow J(X')$$

    **Segurança:** nenhum estado que satisfaz J é um estado de erro.

    $$J(X)\Rightarrow\neg E(X)$$

    Estas condições são verificadas através de três consultas de
    insatisfazibilidade:

    $$I(X)\land\neg J(X)$$

    $$J(X)\land T(X,X')\land\neg J(X')$$

    $$J(X)\land E(X)$$

    Se as três fórmulas forem insatisfazíveis, J constitui um invariante
    indutivo que demonstra a segurança do sistema.

    Esta validação é independente do algoritmo utilizado para obter
    o invariante.
    """)


@app.cell
def _(And, Not, instanciar, z3):
    # Código gerado pela LLM (ChatGPT), seguindo as três
    # condições de insatisfazibilidade exigidas pelo enunciado.

    def e_invariante(S, inv):
        """Verifica se inv é um invariante indutivo de segurança."""

        invp = instanciar(inv, S["X"], S["Xp"])

        condicoes = {
            "Inicialização": And(S["I"], Not(inv)),
            "Preservação": And(inv, S["T"], Not(invp)),
            "Segurança": And(inv, S["E"])
        }

        valido = True

        for nome, formula in condicoes.items():
            solver = z3.Solver()
            solver.add(formula)

            resultado = solver.check()

            if resultado != z3.unsat:
                print(f"{nome}: {resultado}")
                valido = False

        return valido

    return (e_invariante,)


@app.cell
def _(Not, Or, anel, bfs, e_invariante, fixar_estado, mo, z3):
    # Código gerado pela LLM (ChatGPT).

    _S = anel(2)

    # Candidato que falha a inicialização.
    assert not e_invariante(_S, z3.BoolVal(False))

    # Candidato que falha a segurança.
    assert not e_invariante(_S, z3.BoolVal(True))

    # A propriedade de segurança não é 1-indutiva.
    assert not e_invariante(_S, Not(_S["E"]))

    # O conjunto exato dos estados acessíveis constitui
    # um invariante indutivo de segurança neste sistema.
    _inv_bfs = Or([
        fixar_estado(_S["X"], _estado)
        for _estado in bfs(2)["visitados"]
    ])

    assert e_invariante(_S, _inv_bfs)

    mo.md("**Testes do validador de invariantes: OK**")


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ### 3.2. Property Directed Reachability (PDR)

    Utilizamos a implementação do PDR disponibilizada pelo docente em
    [pdr_lia.py](https://github.com/jmvalenca/LC/blob/33f815158e936e97193b447fbdff691174d8e302/cap4/pdr_lia.py).

    O algoritmo procura automaticamente um invariante indutivo através
    da construção de frames, do bloqueio de estados, da generalização
    de lemas e da sua propagação até atingir um ponto fixo.

    Como esta implementação trabalha com aritmética linear inteira
    (LIA), traduzimos cada variável booleana $v$ para uma variável
    inteira $\widehat v$, com a seguinte correspondência:

    $$v\longmapsto(\widehat v=1)$$

    Restringimos o domínio das variáveis inteiras através de:

    $$
    D(\widehat X)\equiv
    \bigwedge_{\widehat v\in\widehat X}(0\leq\widehat v\leq1)
    $$

    O CFA possui três locais e três ramos:

    | Ramo | Finalidade |
    |---|---|
    | system → do | Inicialização do sistema |
    | do → do | Execução das transições do protocolo |
    | do → error | Deteção de um estado de erro |

    As relações associadas aos ramos são:

    $$
    \tau_{\mathrm{system,do}}=
    \widehat I(\widehat X')\land D(\widehat X')
    $$

    $$
    \tau_{\mathrm{do,do}}=
    D(\widehat X)\land
    \widehat T(\widehat X,\widehat X')\land
    D(\widehat X')
    $$

    $$
    \tau_{\mathrm{do,error}}=
    D(\widehat X)\land\widehat E(\widehat X)
    \land(\widehat X'=\widehat X)\land D(\widehat X')
    $$

    A tradução é efetuada diretamente sobre as fórmulas do SFOTS,
    sem acrescentar invariantes ou alterar as regras do protocolo.

    O algoritmo original do docente é reutilizado sem alterações,
    excluindo apenas as componentes de demonstração e interface
    que não são necessárias neste trabalho.

    A tradução, a integração e a validação foram desenvolvidas
    com auxílio da LLM (ChatGPT).
    """)


if __name__ == "__main__":
    app.run()
