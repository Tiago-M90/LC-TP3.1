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
    return (formatar_estado,)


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


@app.cell
def _(z3):
    # Código original do docente — cap4/pdr_lia.py.
    # Reutilizado sem alterações.

    def mbp(model, elim, fml):
        """Model-based projection: elimina as variáveis `elim` de `fml`, guiado por `model`.
        O resultado R satisfaz  model ⊨ R  e  R → ∃ elim · fml."""
        n = len(elim)
        arr = (z3.z3types.Ast * n)(*[v.as_ast() for v in elim])
        r = z3.Z3_qe_model_project(fml.ctx_ref(), model.model, n, arr, fml.as_ast())
        return z3.ExprRef(r, fml.ctx)


    def literais(f):
        """Fórmula (conjunção) -> lista de literais; igualdades inteiras partidas em ≤ e ≥."""
        f = z3.simplify(f)
        if z3.is_true(f):
            return []
        if z3.is_and(f):
            return [l for c in f.children() for l in literais(c)]
        if z3.is_eq(f) and z3.is_int(f.arg(0)):
            return [f.arg(0) <= f.arg(1), f.arg(0) >= f.arg(1)]
        return [f]


    def conj(cubo):
        return z3.And(cubo) if len(cubo) > 1 else (cubo[0] if cubo else z3.BoolVal(True))

    return conj, literais, mbp


@app.cell
def _(z3):
    # Código original do docente — cap4/pdr_lia.py.
    # Reutilizado sem alterações.

    class CFA:
        """Variáveis inteiras, local inicial, local de erro e uma relação τ(X,X') por ramo."""

        def __init__(self, nomes, ramos, programa, init="system", error="error"):
            self.nomes = nomes
            self.X = [z3.Int(n) for n in nomes]
            self.Xp = [z3.Int(n + "'") for n in nomes]
            self.init, self.error = init, error
            self.ramos = ramos
            self.programa = programa
            self.locais = sorted({l for e in ramos for l in e},
                                 key=lambda l: (l != init, l == error))

        def linha(self, f):                 # f(X) -> f(X')
            return z3.substitute(f, *zip(self.X, self.Xp))

        def entradas(self, l):              # ramos que chegam a l
            return [(a, t) for (a, b), t in self.ramos.items() if b == l]

    return (CFA,)


@app.cell
def _(conj, literais, mbp, z3):
    # Código original do docente — cap4/pdr_lia.py.
    # Reutilizado sem alterações.

    class Limite(Exception):
        pass


    class PDR:
        def __init__(self, S, generalizar=True, usar_mbp=True, max_N=10, max_passos=300):
            self.S, self.generalizar, self.usar_mbp = S, generalizar, usar_mbp
            self.max_N, self.max_passos = max_N, max_passos
            self.lemas = {l: [] for l in S.locais}    # local -> [[cubo, nível]] ; lema = ¬cubo
            self.N, self.passos, self.log = 0, 0, []

        def nota(self, acao, local, formula):
            self.log.append({"N": self.N, "ação": acao, "local": local, "fórmula": formula})

        def F(self, i, l):
            """Frame F_i(ℓ): conjunção dos lemas de nível ≥ i."""
            if l == self.S.init:
                return z3.BoolVal(True)
            if i == 0:
                return z3.BoolVal(False)
            return z3.And([z3.Not(conj(c)) for c, k in self.lemas[l] if k >= i])

        def tem_predecessor(self, cubo, l, i):
            """Algum ramo (a,l) com F_{i-1}(a) ∧ τ ∧ cubo' satisfazível?"""
            for a, tau in self.S.entradas(l):
                s = z3.Solver()
                s.add(self.F(i - 1, a), tau, self.S.linha(conj(cubo)))
                if s.check() == z3.sat:
                    return a, tau, s.model()
            return None

        def predecessor(self, tau, cubo, m):
            S = self.S
            if self.usar_mbp:      # cubo de (des)igualdades lineares: cobre infinitos estados
                return literais(mbp(m, S.Xp, z3.And(tau, S.linha(conj(cubo)))))
            return [v == m.eval(v, model_completion=True) for v in S.X]   # um só estado

        def generaliza(self, cubo, l, i):
            """Retira literais enquanto o cubo continuar sem predecessores em F_{i-1}."""
            if not self.generalizar:
                return cubo
            cubo = list(cubo)
            for lit in list(cubo):
                menor = [k for k in cubo if not k.eq(lit)]
                if self.tem_predecessor(menor, l, i) is None:
                    cubo = menor
            return cubo

        def novo_lema(self, cubo, l, nivel):
            for lem in self.lemas[l]:
                if len(lem[0]) == len(cubo) and all(a.eq(b) for a, b in zip(lem[0], cubo)):
                    lem[1] = max(lem[1], nivel)
                    return
            self.lemas[l].append([cubo, nivel])

        def bloqueia(self, cubo, l, i):
            """Trata a obrigação (cubo, l, i). Devolve None ou o caminho de um contra-exemplo."""
            S = self.S
            pilha = [(cubo, l, i, None)]
            while pilha:
                self.passos += 1
                if self.passos > self.max_passos:
                    raise Limite
                ob = pilha[-1]
                cubo, l, i, _ = ob
                if l == S.init:                       # P_system = True: é um estado inicial
                    caminho = []
                    while ob:
                        caminho.append(ob[1])
                        ob = ob[3]
                    self.nota("contra-exemplo", "", " → ".join(caminho))
                    return caminho
                r = self.tem_predecessor(cubo, l, i)
                if r is None:
                    g = self.generaliza(cubo, l, i)
                    j = i                             # empurra o lema o mais longe possível
                    while j < self.N and self.tem_predecessor(g, l, j + 1) is None:
                        j += 1
                    self.novo_lema(g, l, j)
                    self.nota(f"lema em F_{j}", l, str(z3.simplify(z3.Not(conj(g)))))
                    pilha.pop()
                else:
                    a, tau, m = r
                    p = self.predecessor(tau, cubo, m)
                    self.nota(f"obrigação de nível {i - 1}", a, str(conj(p)))
                    pilha.append((p, a, i - 1, ob))
            return None

        def propaga(self):
            """Empurra lemas; devolve i se F_i = F_{i+1} em todos os locais."""
            for i in range(1, self.N + 1):
                for l in self.S.locais:
                    for lem in self.lemas[l]:
                        if lem[1] == i and self.tem_predecessor(lem[0], l, i + 1) is None:
                            lem[1] = i + 1
                if all(k != i for l in self.S.locais for _, k in self.lemas[l]):
                    return i
            return None

        def resolve(self):
            S = self.S
            try:
                while self.N < self.max_N:
                    self.N += 1
                    self.nota("novo frame", "", f"N = {self.N}")
                    cex = self.bloqueia([], S.error, self.N)
                    if cex:
                        return "unsat", cex
                    i = self.propaga()
                    if i is not None:
                        self.nota("ponto fixo", "", f"F_{i} = F_{i + 1}")
                        return "sat", {l: z3.simplify(self.F(i + 1, l)) for l in S.locais}
            except Limite:
                self.nota("limite de passos", "", f"{self.max_passos} obrigações tratadas")
            return "unknown", None

    return (PDR,)


@app.cell
def _(z3):
    # Código original do docente — cap4/pdr_lia.py.
    # Reutilizado sem alterações.

    def e_modelo(S, inv):
        """Verificação independente: `inv` satisfaz todas as CHC's?"""
        if not z3.is_true(inv[S.init]):
            return False
        for (a, b), tau in S.ramos.items():
            s = z3.Solver()
            s.add(inv[a], tau, z3.Not(S.linha(inv[b])))
            if s.check() != z3.unsat:
                return False
        s = z3.Solver()
        s.add(inv[S.error])
        return s.check() == z3.unsat

    return (e_modelo,)


@app.cell
def _(And, CFA, Not, instanciar, z3):
    # Código gerado pela LLM (ChatGPT).
    # Tradução simplificada do SFOTS proposicional para LIA.
    # Integração da versão C selecionada experimentalmente.

    def para_cfa(S):
        nomes = [str(v) for v in S["X"]]

        X = [z3.Int(n) for n in nomes]
        Xp = [z3.Int(n + "'") for n in nomes]

        D = And([And(v >= 0, v <= 1) for v in X])
        Dp = And([And(v >= 0, v <= 1) for v in Xp])

        B = [v == 1 for v in X]
        Bp = [v == 1 for v in Xp]

        I = instanciar(S["I"], S["X"], Bp)

        T = instanciar(
            S["T"],
            S["X"] + S["Xp"],
            B + Bp
        )

        E = instanciar(S["E"], S["X"], B)

        # Simplificação das equivalências booleanas.
        substituicoes = []

        for v, vp in zip(X, Xp):
            substituicoes.extend([
                ((vp == 1) == (v == 1), vp == v),
                ((v == 1) == (vp == 1), v == vp)
            ])

        T = z3.substitute(T, *substituicoes)

        # Simplificação das expressões booleanas falsas.
        substituicoes = [
            (Not(v == 1), v == 0)
            for v in X + Xp
        ]

        I = z3.substitute(I, *substituicoes)
        T = z3.substitute(T, *substituicoes)
        E = z3.substitute(E, *substituicoes)

        ramos = {
            ("system", "do"): And(I, Dp),

            ("do", "do"): And(D, T, Dp),

            ("do", "error"): And(
                D, E, And([a == b for a, b in zip(X, Xp)]), Dp
            )
        }

        return CFA(
            nomes,
            ramos,
            f"Anel N={S['N']}, regenera={S['regenera']}"
        )


    def para_booleano(S, C, inv):
        """Converte o invariante inteiro para as variáveis booleanas."""
        return z3.simplify(
            instanciar(
                inv,
                C.X,
                [z3.If(v, 1, 0) for v in S["X"]]
            )
        )

    return para_booleano, para_cfa


@app.cell
def _(And, Or, anel, instanciar, mo, para_cfa, verificar_equivalencia, z3):
    # Código gerado pela LLM (ChatGPT).

    for _N in (2, 3):
        for _regenera in (False, True):
            _S = anel(_N, _regenera)
            _C = para_cfa(_S)

            # Codificação booleana das variáveis inteiras
            _origem = _C.X + _C.Xp
            _destino = [
                z3.If(v, 1, 0)
                for v in _S["X"] + _S["Xp"]
            ]

            _Ip = instanciar(_S["I"], _S["X"], _S["Xp"])

            _identidade = And([
                a == b for a, b in zip(_S["X"], _S["Xp"])
            ])

            _esperadas = {
                ("system", "do"): _Ip,
                ("do", "do"): _S["T"],
                ("do", "error"): And(_S["E"], _identidade)
            }

            for _ramo, _esperada in _esperadas.items():
                _tau = _C.ramos[_ramo]

                # Equivalência no domínio booleano
                verificar_equivalencia(
                    instanciar(_tau, _origem, _destino),
                    _esperada,
                    str(_ramo)
                )

                # Verificação das restrições de domínio
                _variaveis = (
                    _C.Xp if _ramo[0] == "system"
                    else _C.X + _C.Xp
                )

                _dominio = And([
                    Or(v == 0, v == 1) for v in _variaveis
                ])

                verificar_equivalencia(
                    _tau,
                    And(_tau, _dominio),
                    f"Domínio de {_ramo}"
                )

    mo.md("**Validação da tradução do SFOTS para CFA: OK**")


@app.cell
def _(PDR, e_invariante, e_modelo, para_booleano, para_cfa):
    # Código gerado pela LLM (ChatGPT).
    # Execução e validação independente do resultado do PDR.

    from time import perf_counter


    def executar_pdr(S, max_N=10, max_passos=300,
                     generalizar=True, usar_mbp=True):

        C = para_cfa(S)

        pdr = PDR(
            C,
            generalizar=generalizar,
            usar_mbp=usar_mbp,
            max_N=max_N,
            max_passos=max_passos
        )

        inicio = perf_counter()
        resultado, testemunha = pdr.resolve()
        tempo = perf_counter() - inicio

        inv = None
        modelo_valido = None
        invariante_valido = None

        if resultado == "sat":
            modelo_valido = e_modelo(C, testemunha)

            inv = para_booleano(S, C, testemunha["do"])
            invariante_valido = e_invariante(S, inv)

            estado = (
                "Seguro"
                if modelo_valido and invariante_valido
                else "Invariante inválido"
            )

        elif resultado == "unsat":
            estado = "Inseguro"

        else:
            estado = "Inconclusivo"

        return {
            "resultado": resultado,
            "estado": estado,
            "tempo": tempo,
            "frames": pdr.N,
            "obrigacoes": pdr.passos,
            "testemunha": testemunha,
            "invariante": inv,
            "modelo_valido": modelo_valido,
            "invariante_valido": invariante_valido
        }

    return executar_pdr, perf_counter


@app.cell
def _(anel, bfs, executar_pdr, mo, z3):
    # Código gerado pela LLM (ChatGPT).

    resultados_pdr = {}
    _linhas = []
    _invariantes = []

    for _N in (2, 3):
        _S = anel(_N)
        _r = executar_pdr(_S)

        resultados_pdr[_N] = _r

        # A BFS é utilizada apenas como referência independente.
        _seguro_bfs = not bfs(_N)["erros"]

        if _r["estado"] in ("Seguro", "Inseguro"):
            _concorda = (_r["estado"] == "Seguro") == _seguro_bfs
            assert _concorda, f"Discordância com a BFS para N={_N}"
        else:
            _concorda = None

        _linhas.append({
            "N": _N,
            "Resultado": _r["resultado"],
            "Estado": _r["estado"],
            "Tempo (s)": round(_r["tempo"], 4),
            "Frames": _r["frames"],
            "Obrigações": _r["obrigacoes"],
            "e_modelo": _r["modelo_valido"],
            "e_invariante": _r["invariante_valido"],
            "Concordância BFS": _concorda
        })

        if _r["invariante"] is not None:
            _invariantes.append(
                f"#### Invariante obtido para N = {_N}\n\n"
                "**Representação em LIA:**\n\n"
                f"```lisp\n{_r['testemunha']['do'].sexpr()}\n```\n\n"
                "**Representação no SFOTS original:**\n\n"
                f"```lisp\n{_r['invariante'].sexpr()}\n```"
            )

    mo.vstack([
        mo.md(f"""
    ### 3.3. Resultados do PDR

    Parâmetros de execução:

    - Generalização: ativada.
    - MBP: ativada.
    - Limite de frames: 10.
    - Limite de obrigações: 300.
    - Versão do Z3: {z3.get_version_string()}.

    O tempo apresentado corresponde exclusivamente à execução do PDR.
    """),
        mo.ui.table(_linhas, selection=None),
        mo.md("\n\n---\n\n".join(_invariantes))
    ])
    return (resultados_pdr,)


@app.cell
def _(anel, bfs, executar_pdr, mo, resultados_pdr):
    # Código gerado pela LLM (ChatGPT).
    # Repetição para N=3 com aumento do limite de obrigações.

    resultado_pdr_600 = executar_pdr(anel(3), max_passos=600)

    _linhas = []

    for _limite, _r in (
        (300, resultados_pdr[3]),
        (600, resultado_pdr_600)
    ):
        _linhas.append({
            "Limite de obrigações": _limite,
            "Resultado": _r["resultado"],
            "Estado": _r["estado"],
            "Tempo (s)": round(_r["tempo"], 4),
            "Frames": _r["frames"],
            "Obrigações": _r["obrigacoes"],
            "e_modelo": _r["modelo_valido"],
            "e_invariante": _r["invariante_valido"]
        })

    if resultado_pdr_600["estado"] in ("Seguro", "Inseguro"):
        assert (
            resultado_pdr_600["estado"] == "Seguro"
        ) == (not bfs(3)["erros"])

    mo.vstack([
        mo.md("#### Influência do limite de obrigações para N=3"),
        mo.ui.table(_linhas, selection=None),
        mo.md(
            "**Invariante obtido no SFOTS original:**\n\n"
            f"```lisp\n{resultado_pdr_600['invariante'].sexpr()}\n```"
            if resultado_pdr_600["invariante"] is not None
            else "Não foi obtido um invariante."
        )
    ])


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ### 3.4. Discussão dos resultados do PDR

    *Resultados históricos obtidos durante o desenvolvimento,
    utilizando a tradução original para LIA (versão A).
    As tabelas produzidas pela execução atual do notebook utilizam
    a tradução definitiva (versão C).*

    | N | Limite de obrigações | Resultado | Tempo (s) | Frames | Obrigações |
    |---:|---:|---|---:|---:|---:|
    | 2 | 300 | sat | 16,1564 | 7 | 65 |
    | 3 | 300 | unknown | 153,1217 | 8 | 301 |
    | 3 | 600 | sat | 135,3049 | 7 | 319 |

    Para N=2, o PDR demonstrou a segurança com os parâmetros originais
    do docente.

    Para N=3, a primeira execução atingiu o limite de obrigações sem
    encontrar um invariante. O aumento desse limite para 600 permitiu,
    na segunda execução, atingir um ponto fixo e demonstrar a segurança.

    Os invariantes obtidos passaram nas verificações independentes
    e_modelo e e_invariante, confirmando a segurança no CFA traduzido
    e no SFOTS original. Os resultados conclusivos concordam com a BFS.

    Apesar de a segunda execução para N=3 apresentar um tempo inferior,
    não podemos concluir que aumentar o limite melhora o desempenho.

    As execuções são independentes e podem apresentar diferenças nos
    modelos encontrados pelo solver, nos lemas aprendidos e nas condições
    de execução. Seriam necessárias várias repetições para avaliar
    essa variabilidade.

    Os tempos observados motivam uma análise posterior da eficiência
    da tradução para LIA, que será considerada na quinta alínea.

    *Discussão elaborada com auxílio da LLM (ChatGPT), a partir dos
    resultados experimentais obtidos pelo grupo.*
    """)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ### 3.5. Verificação por interpolantes e invariantes

    Seguimos o algoritmo apresentado na primeira parte do Capítulo 4:

    - [Model-checking com interpolantes e invariantes](https://github.com/jmvalenca/LC/blob/main/cap4/cap4_1_mc_interpolantes.py)
    - [Interpolantes e invariantes](https://github.com/jmvalenca/LC/blob/main/cap4/cap4_1_interpolantes_invariantes.py)
    - [Interpolação através de CHCs](https://github.com/jmvalenca/LC/blob/main/cap4/cap4_3_chc_exemplos.py)

    Consideramos as relações de acessibilidade:

    $$
    R_n=I(X_0)\land\bigwedge_{i=0}^{n-1}T(X_i,X_{i+1})
    $$

    $$
    U_m=E(Y_0)\land\bigwedge_{j=0}^{m-1}T(Y_{j+1},Y_j)
    $$

    Se a fórmula

    $$Q_{n,m}=R_n\land(X_n=Y_m)\land U_m$$

    for satisfazível, existe um traço de erro com n+m transições.

    Caso contrário, calculamos um interpolante C de:

    $$A=R_n\land(X_n=Y_m),\qquad B=U_m$$

    O interpolante satisfaz $A\Rightarrow C$ e
    $C\land B\Rightarrow\bot$, contendo apenas variáveis comuns
    a A e B.

    O seu cálculo é efetuado através de duas CHCs, resolvidas pelo Spacer.

    #### Rotina do majorante

    Se C não for preservado pela relação de transição, procuramos
    um majorante invariante M, inicialmente igual a C.

    Calculamos um interpolante $C^*$ de:

    $$A^*=M(X_n)\land T(X_n,Y_m),\qquad B=U_m$$

    Se $A^*\land B$ for satisfazível, a rotina falha.
    Caso contrário:

    - Se $C^*\Rightarrow M$, encontramos um majorante invariante.
    - Caso contrário, atualizamos $M\leftarrow M\lor C^*$.

    #### Estratégia de incremento

    Adotamos a estratégia «só m», mantendo n=0.

    Esta escolha permite que os interpolantes utilizem variáveis
    de espera e de posse do testemunho, que não aparecem diretamente
    no predicado de erro.

    #### Complementação do certificado

    Um candidato invariante C que separa I de $U_m$ pode não excluir
    diretamente os estados de erro quando m>0.

    Caso C não passe em e_invariante, definimos:

    $$B_0(X)=E(X)$$

    $$
    B_{j+1}(X)=\exists X'\cdot(T(X,X')\land B_j(X'))
    $$

    E completamos o certificado através de:

    $$
    J(X)=C(X)\land\bigwedge_{j=0}^{m-1}\neg B_j(X)
    $$

    O predicado resultante exclui os estados que podem atingir o erro
    em menos de m transições.

    O invariante final é sempre validado através de e_invariante.

    A implementação adapta os materiais do docente à representação
    do SFOTS desenvolvida neste trabalho, com auxílio da LLM (ChatGPT).
    """)


@app.cell
def _(z3):
    # Código original do docente — cap4/cap4_3_chc_exemplos.py.
    # Reutilizado sem alterações.

    def free_vars(fml):
        """Conjunto das constantes não interpretadas de uma fórmula."""
        seen, vs = set(), set()

        def fv(f):
            if f in seen:
                return
            seen.add(f)
            if z3.is_app(f):
                if f.num_args() == 0 and f.decl().kind() == z3.Z3_OP_UNINTERPRETED:
                    vs.add(f)
                for ch in f.children():
                    fv(ch)
            elif z3.is_quantifier(f):
                fv(f.body())

        fv(fml)
        return vs


    def interpolate(A, B, timeout=10_000):
        """Interpolação de Craig binária por redução a CHC."""
        As, Bs = free_vars(A), free_vars(B)
        shared = sorted(As & Bs, key=str)
        Itp = z3.Function("Itp", *([v.sort() for v in shared] + [z3.BoolSort()]))
        C = Itp(*shared)
        chc0 = z3.ForAll(list(As), z3.Implies(A, C))
        chc1 = z3.ForAll(list(Bs), z3.Implies(z3.And(C, B), z3.BoolVal(False)))
        solver = z3.SolverFor("HORN")
        solver.set("timeout", timeout)
        solver.add(chc0, chc1)
        r = solver.check()
        return r, (solver.model().eval(C) if r == z3.sat else None)

    return free_vars, interpolate


@app.cell
def _(Not, free_vars, interpolate, z3):
    # Código adaptado pela LLM (ChatGPT) dos materiais do Capítulo 4.

    def tem_quantificadores(f):
        if z3.is_quantifier(f):
            return True
        return z3.is_app(f) and any(
            tem_quantificadores(ch) for ch in f.children()
        )


    def sem_quantificadores(f, timeout=10_000):
        if tem_quantificadores(f):
            g = z3.Goal()
            g.add(f)

            try:
                f = z3.TryFor(z3.Tactic("qe"), timeout)(g).as_expr()
            except z3.Z3Exception as e:
                raise RuntimeError(f"Eliminação de quantificadores: {e}")

            if tem_quantificadores(f):
                raise RuntimeError("Não foi possível eliminar os quantificadores.")

        return z3.simplify(f)


    def consulta_unsat(*formulas, timeout=10_000):
        solver = z3.Solver()
        solver.set("timeout", timeout)
        solver.add(*formulas)

        resultado = solver.check()

        if resultado == z3.unknown:
            raise RuntimeError(f"Solver: {solver.reason_unknown()}")

        return resultado == z3.unsat


    def interpolante_chc(A, B, timeout=10_000):
        resultado, C = interpolate(A, B, timeout)

        if resultado != z3.sat:
            raise RuntimeError(f"Interpolação: {resultado}")

        C = sem_quantificadores(C, timeout)

        if not free_vars(C) <= (free_vars(A) & free_vars(B)):
            raise RuntimeError("Interpolante com variáveis não partilhadas.")

        if not (
            consulta_unsat(A, Not(C), timeout=timeout)
            and consulta_unsat(C, B, timeout=timeout)
        ):
            raise RuntimeError("Interpolante inválido.")

        return C

    return consulta_unsat, interpolante_chc, sem_quantificadores


@app.cell
def _(
    And,
    Not,
    Or,
    clone,
    consulta_unsat,
    e_invariante,
    instanciar,
    interpolante_chc,
    perf_counter,
    sem_quantificadores,
    z3,
):
    # Código adaptado pela LLM (ChatGPT) de
    # cap4/cap4_1_mc_interpolantes.py do docente.
    # Estratégia "só m" e complementação do certificado.

    def itp_mc(S, max_iter=10, max_maj=8, timeout=10_000):
        inicio = perf_counter()

        X0 = clone(S, "X0")
        X1 = clone(S, "X1")
        Y = [clone(S, f"Y{j}") for j in range(max_iter)]

        R0 = instanciar(S["I"], S["X"], X0)
        Um = instanciar(S["E"], S["X"], Y[0])

        def em(f, x):
            return instanciar(f, S["X"], x)

        def T(x, y):
            return instanciar(
                S["T"], S["X"] + S["Xp"], x + y
            )

        def inconsistente(*fs):
            return consulta_unsat(*fs, timeout=timeout)

        def itp(A, B, topo):
            C = interpolante_chc(A, B, timeout)
            return instanciar(C, topo, S["X"])

        resultado = "unknown"
        invariante = None
        complementado = False
        iteracoes = 0
        iteracoes_maj = 0
        motivo = "Limite de iterações atingido."
        m = 0

        try:
            for m in range(max_iter):
                iteracoes += 1
                Ym = Y[m]

                # 1. Verificação da acessibilidade
                A = And(
                    R0,
                    And([a == b for a, b in zip(X0, Ym)])
                )

                if not inconsistente(A, Um):
                    resultado = "unsafe"
                    motivo = "Existe um traço de erro."
                    break

                # 2. Cálculo do interpolante
                C = itp(A, Um, Ym)
                candidato = None

                # 3. Verificação de invariância
                if inconsistente(
                    em(C, X0), T(X0, X1), Not(em(C, X1))
                ):
                    candidato = C

                # 4. Rotina do majorante
                else:
                    M = C

                    for _ in range(max_maj):
                        iteracoes_maj += 1

                        A5 = And(em(M, X0), T(X0, Ym))

                        if not inconsistente(A5, Um):
                            break

                        Cs = itp(A5, Um, Ym)

                        if inconsistente(Cs, Not(M)):
                            candidato = M
                            break

                        M = z3.simplify(Or(M, Cs))

                # 5. Validação e eventual complementação
                if candidato is not None:

                    valido = e_invariante(S, candidato)

                    if not valido and m > 0:
                        complementado = True
                        B = S["E"]

                        for j in range(m):
                            candidato = And(candidato, Not(B))

                            if j + 1 < m:
                                Bp = em(B, S["Xp"])

                                B = sem_quantificadores(
                                    z3.Exists(
                                        S["Xp"],
                                        And(S["T"], Bp)
                                    ),
                                    timeout
                                )

                        candidato = z3.simplify(candidato)
                        valido = e_invariante(S, candidato)

                    if valido:
                        resultado = "safe"
                        invariante = candidato
                        motivo = "Invariante validado."
                    else:
                        motivo = "Não foi possível validar o certificado."

                    break

                # 6. Incremento de m através da transição inversa
                if m + 1 < max_iter:
                    Um = And(Um, T(Y[m + 1], Ym))

        except RuntimeError as e:
            motivo = str(e)

        return {
            "resultado": resultado,
            "invariante": invariante,
            "n": 0,
            "m": m,
            "iteracoes": iteracoes,
            "iteracoes_maj": iteracoes_maj,
            "complementado": complementado,
            "invariante_valido": (
                True if resultado == "safe" else None
            ),
            "tempo": perf_counter() - inicio,
            "motivo": motivo
        }

    return (itp_mc,)


@app.cell
def _(anel, bfs, itp_mc, mo):
    # Código gerado pela LLM (ChatGPT).

    resultados_itp = {}
    _linhas = []
    _invariantes = []

    for _N in (2, 3):
        _S = anel(_N)
        _r = itp_mc(_S)

        resultados_itp[_N] = _r

        # Comparação independente com a BFS
        _seguro_bfs = not bfs(_N)["erros"]
        _concorda = None

        if _r["resultado"] in ("safe", "unsafe"):
            _concorda = (
                (_r["resultado"] == "safe") == _seguro_bfs
            )

            assert _concorda, f"Discordância com a BFS para N={_N}"

        _linhas.append({
            "N": _N,
            "Resultado": _r["resultado"],
            "Tempo (s)": round(_r["tempo"], 4),
            "(n, m)": f"({_r['n']}, {_r['m']})",
            "Iterações": _r["iteracoes"],
            "Iterações majorante": _r["iteracoes_maj"],
            "Complementado": _r["complementado"],
            "e_invariante": _r["invariante_valido"],
            "Concordância BFS": _concorda,
            "Observação": _r["motivo"]
        })

        if _r["invariante"] is not None:
            _invariantes.append(
                f"#### Invariante obtido para N = {_N}\n\n"
                f"```lisp\n{_r['invariante'].sexpr()}\n```"
            )

    mo.vstack([
        mo.md("""
    ### 3.6. Resultados dos interpolantes e invariantes

    Parâmetros de execução:

    - Estratégia: só m.
    - Limite de iterações: 10.
    - Limite de iterações do majorante por par: 8.
    - Timeout das consultas SMT e CHC e da eliminação
      de quantificadores: 10 segundos.

    Os invariantes obtidos são validados no SFOTS original.
    A BFS é utilizada exclusivamente como referência independente.
    """),
        mo.ui.table(_linhas, selection=None),
        mo.md(
            "\n\n---\n\n".join(_invariantes)
            or "Não foram obtidos invariantes."
        )
    ])


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ### 3.7. Discussão dos resultados dos interpolantes e invariantes

    *Resultados da experiência inicial dos interpolantes.
    A comparação final utiliza novas execuções e um critério
    uniforme de medição.*

    | N | Resultado | Tempo (s) | Par (n,m) | Iterações | Iterações do majorante |
    |---:|---|---:|---|---:|---:|
    | 2 | safe | 0,7559 | (0,1) | 2 | 7 |
    | 3 | safe | 4,4478 | (0,1) | 2 | 9 |

    O algoritmo demonstrou a segurança do protocolo para ambas as
    instâncias, terminando no par (0,1).

    A estratégia «só m» permitiu obter invariantes válidos sem necessidade
    de complementar os certificados. Ambos passaram nas três condições
    de e_invariante.

    A enumeração das valorações booleanas permitiu ainda confirmar que
    os invariantes obtidos representam exatamente os conjuntos de estados
    acessíveis para estas duas instâncias. Esta igualdade não é uma
    exigência da verificação de segurança, sendo suficiente obter uma
    sobre-aproximação indutiva que exclua os estados de erro.

    Os tempos observados foram inferiores aos do PDR. Contudo, uma
    comparação sistemática, com critérios de medição uniformes e
    instâncias de dimensão crescente, será realizada na quinta alínea.

    Concluímos que ambos os algoritmos demonstraram a segurança do
    protocolo original para N=2 e N=3, em concordância com a BFS.

    *Discussão elaborada com auxílio da LLM (ChatGPT), a partir dos
    resultados experimentais obtidos pelo grupo.*
    """)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## 4. Análise da variante com regeneração do testemunho

    ### 4.1. Verificação de insegurança

    Consideramos agora a variante que acrescenta a regra regenerar:

    $$
    w_i\land\neg t_i\land t'_i
    \land\operatorname{Pres}(\{t_i\})
    $$

    Esta regra permite que um processo à espera e sem testemunho
    gere um novo testemunho, mesmo quando outro processo já possui um.

    Consequentemente, deixa de estar garantida a unicidade do testemunho,
    podendo dois processos entrar simultaneamente na secção crítica.

    Pretendemos verificar se o PDR e o algoritmo de interpolantes
    e invariantes detetam esta insegurança.

    Reutilizamos as implementações anteriores, construindo o SFOTS
    através de anel(N, regenera=True), sem alterar os algoritmos.
    """)


@app.cell
def _(anel, bfs, executar_pdr, itp_mc, mo):
    # Código gerado pela LLM (ChatGPT).

    resultados_regeneracao = {}
    _linhas = []

    for _N in (2, 3):
        _S = anel(_N, regenera=True)

        _limite = 300 if _N == 2 else 600

        _pdr = executar_pdr(_S, max_passos=_limite)
        _itp = itp_mc(_S)

        resultados_regeneracao[_N] = {
            "pdr": _pdr,
            "itp": _itp
        }

        _seguro_bfs = not bfs(_N, regenera=True)["erros"]

        for _algoritmo, _r, _seguro, _inseguro in (
            ("PDR", _pdr, "sat", "unsat"),
            ("Interpolantes", _itp, "safe", "unsafe")
        ):
            _concorda = None

            if _r["resultado"] in (_seguro, _inseguro):
                _concorda = (
                    (_r["resultado"] == _seguro) == _seguro_bfs
                )

                assert _concorda, f"Discordância com a BFS: {_algoritmo}, N={_N}"

            _linhas.append({
                "N": _N,
                "Algoritmo": _algoritmo,
                "Resultado": _r["resultado"],
                "Tempo (s)": round(_r["tempo"], 4),
                "Frames / Iterações": (
                    _r["frames"] if _algoritmo == "PDR"
                    else _r["iteracoes"]
                ),
                "Obrigações / Majorante": (
                    _r["obrigacoes"] if _algoritmo == "PDR"
                    else _r["iteracoes_maj"]
                ),
                "(n,m)": (
                    "—" if _algoritmo == "PDR"
                    else f"({_r['n']},{_r['m']})"
                ),
                "Concordância BFS": _concorda
            })

    mo.vstack([
        mo.md("### Resultados com regeneração"),
        mo.ui.table(_linhas, selection=None)
    ])


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ### 4.2. Bounded Model Checking (BMC)

    Para obter um contraexemplo concreto à propriedade de segurança,
    procuramos um traço de comprimento k que começa num estado inicial
    e termina num estado de erro.

    A fórmula correspondente é:

    $$
    Q_k=I(X_0)\land
    \bigwedge_{i=0}^{k-1}T(X_i,X_{i+1})
    \land E(X_k)
    $$

    Se $Q_k$ for satisfazível, o modelo devolvido pelo Z3 permite
    extrair a sequência de estados do contraexemplo.

    Para garantir um comprimento mínimo, testamos os valores
    $k=0,1,\ldots,K$ por ordem crescente, terminando na primeira
    consulta satisfazível.

    Se todas as consultas forem insatisfazíveis, não existe um
    traço de erro com comprimento inferior ou igual a K.

    A sequência obtida é validada independentemente através das
    regras operacionais do protocolo. A BFS permite confirmar
    o seu comprimento mínimo.

    *Implementação desenvolvida com auxílio da LLM (ChatGPT),
    seguindo a metodologia de verificação em traços limitados.*
    """)


@app.cell
def _(clone, instanciar, z3):
    # Código gerado pela LLM (ChatGPT).

    def bmc(S, K):
        """Devolve o traço de erro mais curto até K transições."""

        if K < 0:
            raise ValueError("K deve ser não negativo.")

        X = [clone(S, f"BMC{i}") for i in range(K + 1)]

        solver = z3.Solver()

        solver.add(
            instanciar(S["I"], S["X"], X[0])
        )

        for k in range(K + 1):

            solver.push()

            solver.add(
                instanciar(S["E"], S["X"], X[k])
            )

            resultado = solver.check()

            if resultado == z3.sat:
                modelo = solver.model()

                return [
                    tuple(
                        z3.is_true(
                            modelo.eval(v, model_completion=True)
                        )
                        for v in x
                    )
                    for x in X[:k + 1]
                ]

            if resultado == z3.unknown:
                raise RuntimeError(solver.reason_unknown())

            solver.pop()

            if k < K:
                solver.add(
                    instanciar(
                        S["T"],
                        S["X"] + S["Xp"],
                        X[k] + X[k + 1]
                    )
                )

        return None

    return (bmc,)


@app.cell
def _(
    anel,
    bfs,
    bmc,
    erro_estado,
    estado_inicial,
    formatar_estado,
    mo,
    sucessores,
):
    # Código gerado pela LLM (ChatGPT).

    tracos_bmc = {}
    _saida = []

    for _N in (2, 3):
        _S = anel(_N, regenera=True)
        _traco = bmc(_S, 10)

        assert _traco is not None, "Não foi encontrado um traço de erro."

        # Validação do estado inicial e do estado final
        assert _traco[0] == estado_inicial(_N)
        assert erro_estado(_traco[-1], _N)

        _linhas = [{
            "Passo": 0,
            "Regra": "Inicialização",
            "Processo": "—",
            "Estado": formatar_estado(_traco[0], _N)
        }]

        # Validação operacional e identificação das regras
        for _i, (_atual, _seguinte) in enumerate(
            zip(_traco, _traco[1:]), start=1
        ):
            _regras = [
                (_regra, _processo)
                for _regra, _processo, _estado
                in sucessores(_atual, _N, regenera=True)
                if _estado == _seguinte
            ]

            assert _regras, f"Transição inválida no passo {_i}"

            _regra, _processo = _regras[0]

            _linhas.append({
                "Passo": _i,
                "Regra": _regra,
                "Processo": str(_processo),
                "Estado": formatar_estado(_seguinte, _N)
            })

        # Confirmação do comprimento mínimo através da BFS
        _comprimento = len(_traco) - 1

        assert _comprimento == bfs(
            _N, regenera=True
        )["distancia_erro"]

        tracos_bmc[_N] = _traco

        _saida.extend([
            mo.md(f"#### Traço de erro para N={_N}"),
            mo.ui.table(_linhas, selection=None),
            mo.md(
                f"**Comprimento mínimo:** {_comprimento} transições.\n\n"
                "**Validação operacional:** OK.\n\n"
                "**Comprimento mínimo confirmado pela BFS:** OK."
            )
        ])

    mo.vstack([
        mo.md("""
    ### 4.3. Contraexemplos obtidos por BMC

    Cada processo é representado pelo triplo (w,c,t).
    Os processos encontram-se ordenados pelo respetivo índice.
    """),
        *_saida
    ])


@app.cell
def _(anel, bmc, mo):
    # Código gerado pela LLM (ChatGPT).

    for _N in (2, 3):
        # Protocolo original: nenhum erro até 10 transições.
        assert bmc(anel(_N), 10) is None

        # Variante insegura: nenhum erro antes de 5 transições.
        assert bmc(anel(_N, regenera=True), 4) is None

    mo.md("**Testes adicionais do BMC: OK**")


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ### 4.4. Discussão dos resultados

    *Resultados históricos da análise inicial da regeneração.
    O PDR utilizava ainda a tradução original para LIA.*

    | N | Algoritmo | Resultado | Tempo (s) | Frames / Iterações | Obrigações / Majorante |
    |---:|---|---|---:|---:|---:|
    | 2 | PDR | unsat | 9,0008 | 7 | 78 |
    | 2 | Interpolantes | unsafe | 1,4525 | 6 | 12 |
    | 3 | PDR | unsat | 115,1916 | 7 | 372 |
    | 3 | Interpolantes | unsafe | 2,3631 | 6 | 12 |

    Ambos os algoritmos detetaram a insegurança da variante com
    regeneração, em concordância com a exploração exaustiva por BFS.

    O algoritmo de interpolantes terminou no par (0,5) para ambas
    as instâncias, identificando a existência de um traço de erro
    com cinco transições.

    O BMC encontrou igualmente um contraexemplo de comprimento
    cinco para N=2 e N=3. A validade dos traços foi confirmada
    através das regras operacionais e a sua minimalidade pela BFS.

    A regeneração permite criar um testemunho adicional enquanto
    outro processo possui o testemunho original. Assim, dois
    processos podem satisfazer a guarda da regra entrar e permanecer
    simultaneamente na secção crítica.

    Os resultados confirmam que a regra de regeneração compromete
    a propriedade de exclusão mútua.

    *Discussão elaborada com auxílio da LLM (ChatGPT), a partir dos
    resultados experimentais obtidos pelo grupo.*
    """)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## 5. Comparação experimental

    ### 5.1. Simplificação da tradução para LIA

    Os tempos obtidos nas alíneas anteriores motivaram uma avaliação
    da representação inteira utilizada pelo PDR.

    Foram consideradas três versões:

    - **A:** tradução original por substituição direta.
    - **B:** substituição das equivalências booleanas entre variáveis
      traduzidas por igualdades inteiras.
    - **C:** versão B, acrescentando a simplificação das expressões
      correspondentes ao valor booleano falso.

    No domínio inteiro $\{0,1\}$, verificam-se as equivalências:

    $$
    (\widehat v'=1)\leftrightarrow(\widehat v=1)
    \equiv\widehat v'=\widehat v
    $$

    $$
    \neg(\widehat v=1)\equiv\widehat v=0
    $$

    A equivalência lógica dos três ramos do CFA foi confirmada
    para N=2 e N=3, com e sem regeneração.

    #### Resultados da experiência

    Para N=3, sem regeneração, realizámos uma execução por versão,
    com generalização e MBP ativadas, um limite de 10 frames
    e 600 obrigações.

    O tempo inclui a tradução, a execução do PDR, a extração
    e a validação do invariante.

    | Versão | Resultado | Tempo (s) | Frames | Obrigações |
    |---|---|---:|---:|---:|
    | A | sat | 92,0863 | 7 | 303 |
    | B | sat | 47,3805 | 8 | 168 |
    | C | sat | 45,1911 | 8 | 162 |

    Todos os invariantes obtidos passaram nas verificações
    e_modelo e e_invariante.

    A versão C apresentou uma redução de aproximadamente 50,9%
    do tempo e 46,5% do número de obrigações relativamente à versão A.

    Adotámos a versão C pela simplicidade da representação e pelos
    resultados observados. Contudo, uma única execução por versão
    não permite estabelecer conclusões gerais de desempenho.

    Após a integração definitiva da versão C, uma nova execução
    do PDR para N=3, sem regeneração e com o limite original
    de 300 obrigações, devolveu sat em 31,0104 segundos,
    com 7 frames e 123 obrigações.

    Este resultado confirmou a capacidade de concluir a verificação
    com os limites originais, embora não permita estabelecer,
    isoladamente, uma melhoria geral de desempenho.

    As simplificações foram integradas diretamente em para_cfa,
    mantendo o algoritmo original do PDR inalterado.

    Os resultados das terceira e quarta alíneas constituem registos
    históricos obtidos antes desta alteração. As experiências
    seguintes utilizam a tradução simplificada.

    *Implementação e análise desenvolvidas com auxílio da LLM
    (ChatGPT), a partir dos resultados obtidos pelo grupo.*
    """)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ### 5.2. Verificação através do Spacer

    Utilizamos a função spacer disponibilizada pelo docente em
    [pdr_lia.py](https://github.com/jmvalenca/LC/blob/main/cap4/pdr_lia.py).

    Ao contrário do algoritmo de interpolantes e invariantes,
    que utiliza o Spacer apenas para calcular interpolantes,
    neste método entregamos ao solver o sistema completo de CHCs.

    Para cada local do CFA, consideramos um predicado desconhecido
    $P_\ell$.

    As cláusulas correspondentes são:

    $$
    \forall X\cdot\top\Rightarrow P_{\mathrm{system}}(X)
    $$

    $$
    \forall X,X'\cdot
    P_\ell(X)\land\tau_{\ell,\ell'}(X,X')
    \Rightarrow P_{\ell'}(X')
    $$

    $$
    \forall X\cdot P_{\mathrm{error}}(X)\Rightarrow\bot
    $$

    O Spacer procura uma interpretação dos predicados que satisfaça
    simultaneamente estas cláusulas.

    Se devolver sat, extraímos o invariante correspondente ao local
    do, convertemo-lo para as variáveis booleanas originais
    e validamo-lo através de e_modelo e e_invariante.

    Utilizamos o mesmo CFA simplificado que será fornecido ao PDR.

    A função original do docente foi adaptada apenas para permitir
    a recolha das estatísticas disponibilizadas pelo solver,
    com auxílio da LLM (ChatGPT).
    """)


@app.cell
def _(z3):
    # Código original do docente — cap4/pdr_lia.py.
    # Adaptação pela LLM (ChatGPT): devolução opcional das
    # estatísticas do solver. Algoritmo e CHCs inalterados.

    def spacer(S, timeout_ms=10_000, devolver_estatisticas=False):
        """O mesmo sistema de CHC's entregue ao Spacer."""

        P = {
            l: z3.Function(
                "P_" + l,
                *[z3.IntSort()] * len(S.X),
                z3.BoolSort()
            )
            for l in S.locais
        }

        s = z3.SolverFor("HORN")
        s.set("timeout", timeout_ms)

        s.add(z3.ForAll(S.X, P[S.init](*S.X)))

        for (a, b), tau in S.ramos.items():
            s.add(z3.ForAll(
                S.X + S.Xp,
                z3.Implies(
                    z3.And(P[a](*S.X), tau),
                    P[b](*S.Xp)
                )
            ))

        s.add(z3.ForAll(
            S.X,
            z3.Implies(P[S.error](*S.X), False)
        ))

        r = s.check()

        inv = None

        if r == z3.sat:
            m = s.model()
            inv = {
                l: z3.simplify(m.eval(P[l](*S.X)))
                for l in S.locais
            }

        # Adaptação: recolha opcional das estatísticas.
        if devolver_estatisticas:
            stats = s.statistics()

            estatisticas = {
                chave: stats.get_key_value(chave)
                for chave in stats.keys()
            }

            return str(r), inv, estatisticas

        return str(r), inv

    return (spacer,)


@app.cell
def _(e_invariante, e_modelo, para_booleano, para_cfa, perf_counter, spacer):
    # Código gerado pela LLM (ChatGPT).

    def executar_spacer(S, timeout_ms=10_000):
        inicio = perf_counter()

        C = para_cfa(S)

        resultado, testemunha, estatisticas = spacer(
            C,
            timeout_ms=timeout_ms,
            devolver_estatisticas=True
        )

        inv = None
        modelo_valido = None
        invariante_valido = None

        if resultado == "sat":
            modelo_valido = e_modelo(C, testemunha)

            inv = para_booleano(S, C, testemunha["do"])
            invariante_valido = e_invariante(S, inv)

            estado = (
                "Seguro"
                if modelo_valido and invariante_valido
                else "Invariante inválido"
            )

        elif resultado == "unsat":
            estado = "Inseguro"

        else:
            estado = "Inconclusivo"

        return {
            "resultado": resultado,
            "estado": estado,
            "tempo": perf_counter() - inicio,
            "testemunha": testemunha,
            "invariante": inv,
            "modelo_valido": modelo_valido,
            "invariante_valido": invariante_valido,
            "estatisticas": estatisticas
        }

    return (executar_spacer,)


@app.cell
def _(anel, bfs, executar_spacer, mo):
    # Código gerado pela LLM (ChatGPT).

    resultados_spacer = {}

    _linhas = []
    _invariantes = []
    _estatisticas = {}

    for _N in (2, 3):
        for _regenera in (False, True):
            _S = anel(_N, regenera=_regenera)
            _r = executar_spacer(_S)

            resultados_spacer[_N, _regenera] = _r

            # Validação independente através da BFS.
            _seguro_bfs = not bfs(
                _N, regenera=_regenera
            )["erros"]

            _concorda = None

            if _r["resultado"] == "sat":
                assert _r["modelo_valido"]
                assert _r["invariante_valido"]

            if _r["estado"] in ("Seguro", "Inseguro"):
                _concorda = (
                    (_r["estado"] == "Seguro") == _seguro_bfs
                )

                assert _concorda

            _linhas.append({
                "N": _N,
                "Regeneração": "Sim" if _regenera else "Não",
                "Resultado": _r["resultado"],
                "Estado": _r["estado"],
                "Tempo (s)": round(_r["tempo"], 4),
                "e_modelo": _r["modelo_valido"],
                "e_invariante": _r["invariante_valido"],
                "Concordância BFS": _concorda
            })

            _titulo = f"N={_N}, regeneração={_regenera}"

            if _r["invariante"] is not None:
                _invariantes.append(
                    f"#### Invariante — {_titulo}\n\n"
                    f"```lisp\n{_r['invariante'].sexpr()}\n```"
                )

            _estatisticas[_titulo] = mo.ui.table([
                {"Estatística": _chave, "Valor": str(_valor)}
                for _chave, _valor in sorted(
                    _r["estatisticas"].items()
                )
            ], selection=None)

    mo.vstack([
        mo.md("### 5.3. Resultados iniciais do Spacer"),
        mo.ui.table(_linhas, selection=None),
        mo.md("\n\n---\n\n".join(_invariantes)),
        mo.md("#### Estatísticas disponibilizadas pelo solver"),
        mo.accordion(_estatisticas)
    ])


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ### 5.4. Metodologia experimental

    Comparamos três algoritmos de verificação de segurança:

    - PDR do docente, utilizando a tradução simplificada para LIA.
    - Algoritmo de interpolantes e invariantes, com estratégia «só m».
    - Spacer aplicado diretamente às CHCs do CFA simplificado.

    Consideramos inicialmente N=2, N=3 e N=4, com e sem regeneração
    do testemunho.

    Realizamos uma execução por algoritmo e instância, utilizando
    o mesmo ambiente e os seguintes parâmetros:

    | Algoritmo | Limites |
    |---|---|
    | PDR | 10 frames e 600 obrigações |
    | Interpolantes | 10 iterações principais, 8 por majorante e 10 s por consulta |
    | Spacer | Timeout de 10 s do solver |

    O tempo é medido através de perf_counter, imediatamente antes
    e depois da execução de cada método, incluindo a tradução,
    a descoberta, a extração e a validação do invariante.

    Excluímos da medição a construção inicial do SFOTS, a BFS,
    a apresentação dos resultados e o cálculo da dimensão do invariante.

    A dimensão dos invariantes corresponde ao número de nós distintos
    da AST da fórmula simplificada, expressa nas variáveis booleanas
    do SFOTS original.

    Os contadores específicos de cada algoritmo são registados
    separadamente, uma vez que não possuem o mesmo significado.

    Adotamos 300 segundos como referência de tempo razoável.
    Este valor constitui um critério de paragem da experiência,
    e não um timeout efetivo do PDR.

    Para N<=3, os resultados são comparados com a BFS.
    Todos os invariantes obtidos são validados independentemente.
    Verificamos também a concordância entre os três algoritmos.

    Uma resposta inconclusiva não constitui uma prova de segurança
    nem de insegurança.

    #### Nota sobre os resultados históricos

    Os resultados das terceira e quarta alíneas foram obtidos antes
    da simplificação da tradução para LIA e com os critérios de medição
    utilizados nessas etapas do desenvolvimento.

    São mantidos como registo histórico. A comparação experimental
    final utiliza exclusivamente a implementação definitiva e um
    critério uniforme de medição.

    *Metodologia desenvolvida com auxílio da LLM (ChatGPT).*
    """)


@app.cell
def _(z3):
    # Código gerado pela LLM (ChatGPT).

    def dimensao_invariante(inv):
        """Conta os nós distintos da AST do invariante simplificado."""

        if inv is None:
            return None

        vistos = set()
        pilha = [z3.simplify(inv)]

        while pilha:
            f = pilha.pop()

            if f.get_id() not in vistos:
                vistos.add(f.get_id())
                pilha.extend(f.children())

        return len(vistos)

    return (dimensao_invariante,)


@app.cell
def _(mo):
    # Código gerado pela LLM (ChatGPT).

    executar_comparacao = mo.ui.run_button(
        label="Executar comparação dos três algoritmos"
    )

    executar_comparacao
    return (executar_comparacao,)


@app.cell
def _(
    anel,
    bfs,
    dimensao_invariante,
    executar_comparacao,
    executar_pdr,
    executar_spacer,
    itp_mc,
    mo,
    perf_counter,
    z3,
):
    # Código gerado pela LLM (ChatGPT).
    # Comparação experimental com critérios uniformes de medição.

    import platform as _platform

    mo.stop(
        not executar_comparacao.value,
        mo.md("Carregue no botão para iniciar a comparação.")
    )

    resultados_comparacao = {}

    _linhas = []
    _concordancias = []
    _limite_tempo = 300

    for _N in (2, 3, 4):

        _parar = False

        for _regenera in (False, True):

            _S = anel(_N, regenera=_regenera)

            _seguro_bfs = (
                not bfs(_N, regenera=_regenera)["erros"]
                if _N <= 3 else None
            )

            _estados = []

            for _algoritmo in ("PDR", "Interpolantes", "Spacer"):

                # Medição uniforme do tempo.
                _inicio = perf_counter()

                if _algoritmo == "PDR":
                    _r = executar_pdr(_S, max_passos=600)

                elif _algoritmo == "Interpolantes":
                    _r = itp_mc(_S)

                else:
                    _r = executar_spacer(_S)

                _tempo = perf_counter() - _inicio

                # Normalização dos resultados.
                if _r["resultado"] in ("sat", "safe"):
                    _valido = (
                        _r["invariante"] is not None
                        and _r["invariante_valido"] is True
                        and (
                            _algoritmo == "Interpolantes"
                            or _r["modelo_valido"] is True
                        )
                    )

                    _estado = (
                        "Seguro" if _valido
                        else "Invariante inválido"
                    )

                elif _r["resultado"] in ("unsat", "unsafe"):
                    _estado = "Inseguro"
                    _valido = None

                else:
                    _estado = "Inconclusivo"
                    _valido = None

                _estados.append(_estado)

                # Validação através da BFS para pequenas instâncias.
                _bfs_ok = None

                if (
                    _seguro_bfs is not None
                    and _estado in ("Seguro", "Inseguro")
                ):
                    _bfs_ok = (
                        (_estado == "Seguro") == _seguro_bfs
                    )

                # Dimensão do invariante validado.
                _dimensao = (
                    dimensao_invariante(_r["invariante"])
                    if _valido else None
                )

                # Estatísticas específicas do Spacer.
                _stats = _r.get("estatisticas", {})

                _linha = {
                    "N": _N,
                    "Regeneração": "Sim" if _regenera else "Não",
                    "Algoritmo": _algoritmo,
                    "Resultado": _r["resultado"],
                    "Estado": _estado,
                    "Tempo (s)": round(_tempo, 4),
                    "Frames PDR": _r.get("frames"),
                    "Obrigações PDR": _r.get("obrigacoes"),
                    "Iterações ITP": _r.get("iteracoes"),
                    "Majorante ITP": _r.get("iteracoes_maj"),
                    "Profundidade Spacer": _stats.get("SPACER max depth"),
                    "Inductive gen Spacer": _stats.get("SPACER inductive gen"),
                    "Dimensão inv.": _dimensao,
                    "Invariante válido": _valido,
                    "Concordância BFS": _bfs_ok
                }

                _linhas.append(_linha)

                resultados_comparacao[_N, _regenera, _algoritmo] = {
                    **_r,
                    "tempo_total": _tempo,
                    "estado_normalizado": _estado,
                    "dimensao_invariante": _dimensao,
                    "concordancia_bfs": _bfs_ok
                }

                if (
                    _tempo > _limite_tempo
                    or _estado in ("Inconclusivo", "Invariante inválido")
                    or _bfs_ok is False
                ):
                    _parar = True

            # Concordância entre os três algoritmos.
            _conclusivos = {
                e for e in _estados
                if e in ("Seguro", "Inseguro")
            }

            if "Invariante inválido" in _estados:
                _concordancia = "Certificado inválido"

            elif len(_conclusivos) > 1:
                _concordancia = "Discordância"

            elif "Inconclusivo" in _estados:
                _concordancia = "Inconclusivo"

            else:
                _concordancia = "Concordância"

            _concordancias.append({
                "N": _N,
                "Regeneração": "Sim" if _regenera else "Não",
                "PDR": _estados[0],
                "Interpolantes": _estados[1],
                "Spacer": _estados[2],
                "Verificação": _concordancia
            })

            if _concordancia != "Concordância":
                _parar = True

        # Termina a dimensão atual antes de decidir se avança.
        if _parar:
            break

    mo.vstack([
        mo.md(f"""
    ### 5.5. Resultados experimentais

    **Ambiente de execução**

    - Sistema: {_platform.platform()}
    - Python: {_platform.python_version()}
    - Z3: {z3.get_version_string()}
    - Marimo: {mo.__version__}
    - Repetições: uma por algoritmo e instância.

    **Resultados detalhados**
    """),
        mo.ui.table(_linhas, selection=None, page_size=18),

        mo.md("#### Concordância entre os algoritmos"),

        mo.ui.table(_concordancias, selection=None),

        mo.md(
            f"**Maior dimensão testada:** N={_N}.\n\n"
            + (
                "Foi atingido um critério de paragem experimental."
                if _parar else
                "Todas as dimensões planeadas foram testadas."
            )
        )
    ])
    return (resultados_comparacao,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ### 5.6. Discussão dos resultados

    #### Tempos de execução

    | N | Regeneração | PDR (s) | Interpolantes (s) | Spacer (s) |
    |---:|---|---:|---:|---:|
    | 2 | Não | 10,2730 | 0,7803 | 0,1434 |
    | 2 | Sim | 13,3388 | 1,1777 | 0,2906 |
    | 3 | Não | 52,8042 | 3,7347 | 0,4204 |
    | 3 | Sim | 37,7673 | 2,2914 | 0,8752 |
    | 4 | Não | 234,8110 | 169,3019 (unknown) | 2,1823 |
    | 4 | Sim | 84,9071 | 4,7044 | 1,5137 |

    O Spacer apresentou os menores tempos em todas as instâncias
    testadas, tendo obtido resultados conclusivos em todos os casos.

    O PDR apresentou tempos superiores e um crescimento significativo
    do custo computacional com o aumento de N, apesar da simplificação
    da tradução para LIA.

    O algoritmo de interpolantes apresentou tempos inferiores aos do
    PDR, mas não conseguiu concluir para N=4 sem regeneração.
    Nesta instância realizou 10 iterações principais e 74 iterações
    da rotina do majorante, atingindo o limite de iterações principais.

    Os contadores dos algoritmos têm significados distintos:
    frames e obrigações no PDR, iterações principais e do majorante
    nos interpolantes, e profundidade e generalização indutiva
    nas estatísticas do Spacer.

    Por esse motivo, não são diretamente comparáveis entre algoritmos.

    #### Dimensão dos invariantes

    | N | PDR | Interpolantes | Spacer |
    |---:|---:|---:|---:|
    | 2 | 69 | 62 | 13 |
    | 3 | 196 | 302 | 25 |
    | 4 | 440 | — | 41 |

    O Spacer produziu os invariantes sintaticamente mais compactos
    nas instâncias estudadas, segundo a métrica de nós distintos da AST.

    A dimensão dos invariantes do PDR aumentou com N. Nos interpolantes,
    observou-se também um aumento entre N=2 e N=3.

    Uma fórmula mais compacta não é necessariamente um invariante
    mais forte. A dimensão sintática depende da representação
    da fórmula e das simplificações aplicadas.

    Todos os invariantes obtidos passaram na validação independente.

    #### Concordância e limite experimental

    Para N=2 e N=3, os três algoritmos concordaram entre si
    e com a exploração exaustiva por BFS.

    Para N=4, os três algoritmos detetaram a insegurança da variante
    com regeneração. Na versão original, o PDR e o Spacer demonstraram
    a segurança, enquanto os interpolantes devolveram unknown.

    Este resultado não contradiz os restantes algoritmos:
    significa apenas que não foi obtido um certificado dentro
    dos limites estabelecidos.

    Assim, N=3 é a maior dimensão para a qual foi confirmada
    a concordância conclusiva dos três algoritmos em ambas as variantes.
    N=4 foi a maior dimensão efetivamente testada.

    Decidimos terminar a comparação nesta dimensão devido ao aumento
    dos tempos de execução e ao resultado inconclusivo observado.

    #### Limitações experimentais

    Foi realizada apenas uma execução por algoritmo e instância.
    Os tempos podem variar com os modelos encontrados pelo solver,
    os lemas aprendidos e as condições de execução.

    Embora o critério de medição seja uniforme, os algoritmos utilizam
    representações e procedimentos internos diferentes.

    Os limites internos também não são diretamente equivalentes.
    Em particular, o limite de referência de 300 segundos não constitui
    um timeout efetivo do PDR.

    Os resultados permitem caracterizar o comportamento observado
    nestas instâncias, mas não estabelecer uma classificação geral
    de desempenho dos algoritmos.

    *Discussão elaborada com auxílio da LLM (ChatGPT), a partir
    dos resultados experimentais obtidos pelo grupo.*
    """)


@app.cell
def _(mo, resultados_comparacao):
    # Código gerado pela LLM (ChatGPT).
    # Apresentação dos resultados já calculados.

    mo.ui.table([
        {
            "N": _N,
            "Regeneração": "Sim" if _regenera else "Não",
            "(n,m)": f"({_r['n']},{_r['m']})",
            "Resultado": _r["resultado"],
            "Observação": _r["motivo"]
        }
        for (_N, _regenera, _algoritmo), _r
        in resultados_comparacao.items()
        if _algoritmo == "Interpolantes"
    ], selection=None)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## 6. Conclusão

    Neste trabalho estudámos a segurança de um protocolo de exclusão
    mútua num anel com testemunho, através de diferentes métodos
    de verificação formal.

    | Alínea | Síntese dos resultados |
    |---|---|
    | 1 — SFOTS | Modelação proposicional parametrizada e validada através das regras operacionais e da BFS. |
    | 2 — k-indução | Identificação de contraexemplos indutivos inacessíveis. Segurança demonstrada para N=2 por 5-indução com traços simples. |
    | 3 — PDR e interpolantes | Demonstração da segurança para N=2 e N=3, com invariantes validados independentemente. |
    | 4 — Regeneração | Deteção da insegurança e obtenção de traços de erro mínimos de cinco transições para N=2 e N=3. |
    | 5 — Comparação | Simplificação da tradução para LIA e comparação experimental do PDR, dos interpolantes e do Spacer até N=4. |

    Os resultados mostram que a k-indução aplicada diretamente
    à propriedade de exclusão mútua pode ser insuficiente.
    A descoberta automática de invariantes permite ultrapassar
    esta limitação.

    A variante com regeneração compromete a exclusão mútua,
    como demonstrado pelos contraexemplos obtidos.

    A comparação experimental evidenciou diferenças no custo
    computacional e na dimensão dos invariantes encontrados.
    O Spacer apresentou os melhores resultados nas instâncias
    estudadas, sem que isso permita generalizar para outros sistemas.

    A validação independente foi essencial para confirmar
    a correção dos certificados e dos contraexemplos.

    As conclusões de segurança referem-se às dimensões efetivamente
    verificadas, não constituindo uma demonstração paramétrica
    para todos os valores de N.

    *Conclusão elaborada com auxílio da LLM (ChatGPT).*
    """)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## 7. Reprodução dos resultados

    ### Requisitos

    - Python.
    - Marimo.
    - Z3-solver.

    As restantes bibliotecas utilizadas pertencem à biblioteca
    padrão do Python.

    As versões do ambiente utilizado são apresentadas na secção 5.5,
    juntamente com os resultados experimentais.

    ### Execução

    O código encontra-se disponível no repositório:

    [LC-TP3.1](https://github.com/Tiago-M90/LC-TP3.1)

    Após obter o repositório, instalar as dependências necessárias:

        python -m pip install marimo z3-solver

    Abrir o notebook:

        python -m marimo edit anel_testemunho.py

    As funções e os testes encontram-se organizados pelas cinco
    alíneas do enunciado.

    Para reproduzir a comparação experimental final, utilizar
    o botão «Executar comparação dos três algoritmos».

    Os parâmetros e critérios de medição encontram-se documentados
    nas respetivas secções.

    Os resultados históricos correspondem a etapas anteriores
    do desenvolvimento, identificadas no relatório.

    Os tempos, os contadores internos e a representação sintática
    dos invariantes podem variar entre execuções, devendo manter-se
    a validade dos certificados e a correção dos resultados
    conclusivos.
    """)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## 8. Utilização de ferramentas LLM

    Na realização deste trabalho foi utilizado o ChatGPT como
    ferramenta de apoio à formulação lógica, implementação,
    validação e análise dos resultados.

    O desenvolvimento decorreu através de um diálogo iterativo,
    no qual o grupo analisou as propostas, tomou decisões
    de implementação, executou os testes e comunicou os resultados
    obtidos.

    ### Identificação das contribuições

    | Componente | Contribuição da LLM |
    |---|---|
    | SFOTS | Formulação e implementação de anel, preservar, clone e instanciar. |
    | Validação operacional | Implementação de sucessores, estado_inicial, erro_estado, fixar_estado, verificar_equivalencia, BFS e respetivos testes. |
    | k-indução | Implementação de k_inducao, apresentação dos contraexemplos e análise dos resultados. |
    | Validação de invariantes | Implementação de e_invariante e respetivos testes. |
    | PDR | Proposta e implementação de para_cfa, para_booleano e executar_pdr. |
    | Interpolantes | Adaptação do algoritmo do docente em itp_mc, funções auxiliares e complementação do certificado. |
    | BMC | Implementação de bmc, identificação das regras e validação dos traços. |
    | Simplificação LIA | Proposta das representações A, B e C, testes de equivalência e integração da versão definitiva. |
    | Spacer | Adaptação da interface da função do docente para recolha de estatísticas e implementação de executar_spacer. |
    | Comparação experimental | Metodologia, medição, dimensão dos invariantes, tabelas e verificações de concordância. |
    | Relatório | Apoio à redação das formulações, discussões, limitações e conclusão. |

    ### Código reutilizado dos materiais do docente

    As funções mbp, literais, conj e e_modelo, bem como as classes
    CFA, Limite e PDR, foram reutilizadas de pdr_lia.py.

    As funções free_vars e interpolate foram reutilizadas de
    cap4_3_chc_exemplos.py.

    O algoritmo de interpolantes foi adaptado de
    cap4_1_mc_interpolantes.py.

    A função spacer foi reutilizada de pdr_lia.py, com uma alteração
    à interface para permitir a recolha de estatísticas.

    Estas componentes encontram-se identificadas no código,
    distinguindo o código original do docente das adaptações
    realizadas com auxílio da LLM.

    ### Contribuição do grupo

    O grupo participou na seleção das estratégias, nas decisões
    sobre a representação do sistema, na execução do notebook,
    na validação dos resultados e na avaliação das alternativas
    propostas.

    Os resultados experimentais apresentados foram obtidos
    através das execuções realizadas pelo grupo.

    ### Diálogo com a LLM

    - [Diálogo de desenvolvimento](INSERIR_LINK_PARTILHADO)
    - [Diálogo de planeamento](INSERIR_LINK_PARTILHADO)

    Os diálogos constituem código complementar ao trabalho,
    de acordo com as orientações do docente.
    """)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## 9. Referências

    - Enunciado do Trabalho Prático 3 — Exercício 1:
      Exclusão mútua num anel com testemunho.
    - Lógica Computacional 2026/2027 — Trabalhos Práticos.
    - Documento do docente sobre a utilização de ferramentas LLM.
    - Materiais dos Capítulos 3 e 4 de Lógica Computacional.
    - [Repositório da disciplina](https://github.com/jmvalenca/LC).
    - [PDR e Spacer](https://github.com/jmvalenca/LC/blob/main/cap4/pdr_lia.py).
    - [Model-checking com interpolantes](https://github.com/jmvalenca/LC/blob/main/cap4/cap4_1_mc_interpolantes.py).
    - [Interpolantes e invariantes](https://github.com/jmvalenca/LC/blob/main/cap4/cap4_1_interpolantes_invariantes.py).
    - [Cláusulas de Horn com restrições](https://github.com/jmvalenca/LC/blob/main/cap4/cap4_3_chc_exemplos.py).
    """)


if __name__ == "__main__":
    app.run()
