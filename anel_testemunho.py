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


if __name__ == "__main__":
    app.run()
