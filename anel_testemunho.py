import marimo

__generated_with = "0.26.0"
app = marimo.App()


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    # Trabalho Prático 3 — Exercício 1

    ## Exclusão mútua num anel com testemunho

    Pretendemos verificar a segurança de um protocolo distribuído em que N processos
    organizados num anel fazem circular um testemunho que permite o acesso à secção crítica.
    Modelamos o protocolo por um SFOTS, estudamos a sua segurança por k-indução, PDR e
    interpolantes, analisamos a variante com regeneração e comparamos os métodos com o Spacer.

    Seguimos o enunciado e os [materiais do docente](https://github.com/jmvalenca/LC).
    As contribuições da LLM (ChatGPT) são identificadas no código e no relatório.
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

    Representamos o protocolo por um SFOTS $\Sigma=\langle X,I,T,E\rangle$,
    com $N\geq2$ processos, numerados de 0 a $N-1$, e sucessor $s(i)=(i+1)\bmod N$.

    | Variável booleana | Significado |
    |---|---|
    | $w_i$ | O processo está à espera de entrar na secção crítica. |
    | $c_i$ | O processo está na secção crítica. |
    | $t_i$ | O processo possui o testemunho. |

    Um processo está inativo quando $\neg w_i\land\neg c_i$. O vetor de estado é

    $$X=(w_0,\ldots,w_{N-1},c_0,\ldots,c_{N-1},t_0,\ldots,t_{N-1}).$$

    O vetor $X'$ contém os clones das variáveis de $X$ e representa o estado seguinte.

    **Estado inicial:** todos os processos estão inativos e só o processo 0 possui o testemunho.

    $$
    I(X)=\bigwedge_{i=0}^{N-1}(\neg w_i\land\neg c_i)
    \land t_0\land\bigwedge_{i=1}^{N-1}\neg t_i
    $$

    **Relação de transição:** cada passo executa uma única regra de um processo.
    Para o conjunto M das variáveis modificadas, definimos

    $$\operatorname{Pres}(M)=\bigwedge_{v\in X\setminus M}(v'=v).$$

    | Regra | Guarda | Efeito | M |
    |---|---|---|---|
    | Pedir | $\neg w_i\land\neg c_i$ | $w'_i$ | $\{w_i\}$ |
    | Entrar | $w_i\land t_i$ | $\neg w'_i\land c'_i$ | $\{w_i,c_i\}$ |
    | Sair | $c_i$ | $\neg c'_i\land\neg t'_i\land t'_{s(i)}$ | $\{c_i,t_i,t_{s(i)}\}$ |
    | Passar | $\neg w_i\land\neg c_i\land t_i$ | $\neg t'_i\land t'_{s(i)}$ | $\{t_i,t_{s(i)}\}$ |
    | Regenerar | $w_i\land\neg t_i$ | $t'_i$ | $\{t_i\}$ |

    Cada relação individual é a conjunção da guarda, do efeito e de $\operatorname{Pres}(M)$.
    A relação global do protocolo original é

    $$
    T(X,X')=\bigvee_{i=0}^{N-1}(T_{\mathrm{pedir},i}\lor T_{\mathrm{entrar},i}
    \lor T_{\mathrm{sair},i}\lor T_{\mathrm{passar},i}).
    $$

    A variante com regeneração acrescenta a quinta regra:

    $$T_{\mathrm{reg}}=T\lor\bigvee_{i=0}^{N-1}T_{\mathrm{regenerar},i}.$$

    **Erro e propriedade de segurança:** dois processos distintos na secção crítica.

    $$E(X)=\bigvee_{0\leq i<j<N}(c_i\land c_j),\qquad P(X)=\neg E(X).$$

    Não impomos invariantes à relação de transição: a segurança deve resultar das regras.

    *Formulação elaborada com auxílio da LLM (ChatGPT).*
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


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ### 1.2. Validação do SFOTS

    A representação operacional em Python é independente das fórmulas do Z3.
    Para N=3, nas duas variantes, testamos I, E, as regras e a relação global sobre
    as 512 valorações possíveis, incluindo estados inacessíveis. Verificamos também
    os clones e a instanciação. A equivalência de A e B corresponde a
    $\operatorname{UNSAT}(\neg(A\leftrightarrow B))$.

    A BFS explora os estados acessíveis sem repetições, por distância crescente a I,
    permitindo identificar erros e o comprimento mínimo dos contraexemplos.
    É a referência independente para pequenas instâncias; o espaço de estados pode
    atingir $2^{3N}$ valorações.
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
    clone,
    erro_estado,
    estado_inicial,
    fixar_estado,
    instanciar,
    mo,
    product,
    sucessores,
    verificar_equivalencia,
):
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

    mo.md("**Validação do SFOTS e da instanciação: OK**")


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

    Consideramos $P(X)=\neg E(X)$ e k+1 clones $X_0,\ldots,X_k$.

    **Caso base:** para cada $j=0,\ldots,k-1$, verificamos a insatisfazibilidade de

    $$I(X_0)\land\bigwedge_{i=0}^{j-1}T(X_i,X_{i+1})\land E(X_j).$$

    **Passo indutivo:** verificamos a insatisfazibilidade de

    $$\bigwedge_{i=0}^{k-1}(P(X_i)\land T(X_i,X_{i+1}))\land E(X_k).$$

    Acrescentamos ao passo indutivo a condição de traços simples:

    $$\bigwedge_{0\leq i<j\leq k}(X_i\neq X_j),$$

    onde dois vetores diferem em pelo menos uma componente.
    A segurança fica demonstrada quando todas as consultas devolvem `unsat`.
    Um passo indutivo `sat` não prova insegurança, pois X0 pode ser inacessível.

    *Formulação elaborada com auxílio da LLM (ChatGPT), seguindo
    [cap3_inducao.py](https://github.com/jmvalenca/LC/blob/main/cap3/cap3_inducao.py).*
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

    _linhas, _tracos = [], []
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
                _sequencia = " → ".join(
                    f"`{formatar_estado(_e, _N)}`" for _e in _cex
                )
                _tracos.append(f"**N={_N}, k={_k}:** {_sequencia}")

            if _r["base"] == "sat":
                _resultado = "Inseguro"
            elif _r["base"] == _r["passo"] == "unsat":
                _resultado = "Provado"
            else:
                _resultado = "Inconclusivo"

            _linhas.append({
                "N": _N, "k": _k, "Caso base": _r["base"],
                "Passo indutivo": _r["passo"], "X0 acessível": _acessivel,
                "Resultado": _resultado
            })

    mo.vstack([
        mo.md("### 2.2. Resultados da k-indução"),
        mo.ui.table(_linhas, selection=None, page_size=10),
        mo.md("### Contraexemplos indutivos\n\nCada estado contém os triplos "
              "(w,c,t) por ordem dos processos; os estados seguem de X0 a Xk.\n\n"
              + "\n\n".join(_tracos))
    ])
    return (formatar_estado,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ### 2.3. Discussão

    Nas experiências realizadas, todos os casos base devolveram `unsat`. Para N=2,
    o passo indutivo devolveu `sat` para k=1,...,4 e `unsat` para k=5, provando a
    segurança por 5-indução com traços simples. Para N=3, não se obteve prova para
    nenhum dos valores testados. A BFS confirmou a inacessibilidade de X0 em todos
    os contraexemplos indutivos encontrados.

    Por exemplo, para N=2 e k=1, o estado $(0,1,0)\ (1,0,1)$, com o processo 0 na
    secção crítica sem testemunho, permite executar entrar(1), chegando a
    $(0,1,0)\ (0,1,1)$, um estado de erro.

    As quatro regras originais preservam conjuntamente a unicidade do testemunho,
    a sua posse pelos processos na secção crítica e a exclusão entre espera e
    secção crítica. Como P não implica estas propriedades, o passo indutivo pode
    considerar estados inacessíveis mesmo com traços simples. Não acrescentámos
    essas propriedades a T nem à k-indução.

    *Análise elaborada com auxílio da LLM (ChatGPT).*
    """)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## 3. Verificação de segurança

    ### 3.1. Validação de invariantes indutivos

    Um predicado J demonstra a segurança quando as três consultas são `unsat`:

    | Condição | Fórmula a verificar |
    |---|---|
    | Inicialização | $I(X)\land\neg J(X)$ |
    | Preservação | $J(X)\land T(X,X')\land\neg J(X')$ |
    | Segurança | $J(X)\land E(X)$ |

    A função `e_invariante` efetua estes testes independentemente do método que
    obteve o certificado.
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

    Reutilizamos o [pdr_lia.py](https://github.com/jmvalenca/LC/blob/main/cap4/pdr_lia.py)
    do docente sem alterar o algoritmo. O PDR constrói frames, bloqueia estados,
    generaliza lemas e propaga-os até atingir um ponto fixo ou encontrar um erro.

    A implementação trabalha em LIA. Traduzimos $v$ por $(\widehat v=1)$,
    restringindo as variáveis inteiras ao domínio binário:

    $$D(\widehat X)=\bigwedge_{\widehat v\in\widehat X}(0\leq\widehat v\leq1).$$

    O CFA contém os locais `system`, `do` e `error`. As relações dos ramos são

    $$\tau_{\mathrm{system,do}}=\widehat I(\widehat X')\land D(\widehat X')$$

    $$\tau_{\mathrm{do,do}}=D(\widehat X)\land\widehat T(\widehat X,\widehat X')\land D(\widehat X')$$

    $$\tau_{\mathrm{do,error}}=D(\widehat X)\land\widehat E(\widehat X)\land
    (\widehat X'=\widehat X)\land D(\widehat X').$$

    A tradução definitiva inclui as simplificações justificadas na secção 5.1.
    A função `para_booleano` substitui cada variável inteira do certificado por
    $\operatorname{If}(v,1,0)$ e simplifica a fórmula. Verificamos o certificado
    no CFA por `e_modelo` e no SFOTS original por `e_invariante`.

    *Tradução e integração desenvolvidas com auxílio da LLM (ChatGPT).*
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


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    **Experiência histórica.** Com a tradução original A, o PDR provou a segurança
    para N=2 com 300 obrigações, mas para N=3 devolveu `unknown` com esse limite.
    Uma execução com 600 obrigações concluiu. Esta diferença motivou a avaliação da
    tradução na secção 5.1; não demonstra que o aumento do limite torne o algoritmo
    mais rápido. Os resultados da implementação definitiva são obtidos na secção 5.4.
    """)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ### 3.3. Interpolantes e invariantes

    Adaptamos o [algoritmo do docente](https://github.com/jmvalenca/LC/blob/main/cap4/cap4_1_mc_interpolantes.py)
    ao SFOTS proposicional. As relações de acessibilidade, para traços de comprimento
    exato, são

    $$R_n=I(X_0)\land\bigwedge_{i=0}^{n-1}T(X_i,X_{i+1}),\qquad
    U_m=E(Y_0)\land\bigwedge_{j=0}^{m-1}T(Y_{j+1},Y_j).$$

    Se $Q_{n,m}=R_n\land(X_n=Y_m)\land U_m$ for satisfazível, existe um traço de erro
    com n+m transições. Caso contrário calculamos um interpolante C de
    $A=R_n\land(X_n=Y_m)$ e $B=U_m$. C contém apenas variáveis livres comuns a A e B.
    As duas CHCs, universalmente quantificadas sobre as variáveis livres, são

    $$A\Rightarrow C,\qquad C\land B\Rightarrow\bot.$$

    Utilizamos `interpolate` da [3.ª parte do Capítulo 4](https://github.com/jmvalenca/LC/blob/main/cap4/cap4_3_chc_exemplos.py).
    O Spacer calcula o interpolante; `qe` elimina quantificadores quando necessário.
    Validamos as condições de interpolação antes de reutilizar a fórmula.

    **Majorante.** Se C não for preservado, iniciamos M=C. Calculamos um interpolante
    $C^*$ de $A^*=M(X_n)\land T(X_n,Y_m)$ e $B=U_m$. Se $A^*\land B$ for satisfazível,
    a rotina falha. Se $C^*\Rightarrow M$, M é invariante; caso contrário atualizamos
    $M\leftarrow M\lor C^*$ e repetimos dentro do limite.

    **Estratégia.** Incrementamos apenas m, mantendo n=0. Com m>0, a relação inversa
    inclui variáveis de espera e posse do testemunho ausentes do predicado de erro.

    **Complementação.** Para m>0, o candidato C (ou majorante) pode separar I de
    $U_m$ sem excluir E diretamente. Só se `e_invariante` falhar, construímos

    $$B_0(X)=E(X),\qquad B_{j+1}(X)=\exists X'\,(T(X,X')\land B_j(X')),$$

    $$J(X)=C(X)\land\bigwedge_{j=0}^{m-1}\neg B_j(X).$$

    J exclui estados que atingem E em menos de m passos. Com n=0, as verificações
    anteriores de acessibilidade garantem a inclusão de I. A preservação decorre
    da preservação de C e da separação de $U_m$. Validamos sempre o certificado final.

    *Adaptação dos materiais do docente com auxílio da LLM (ChatGPT).*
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
def _(mo, resultados_comparacao):
    # Código gerado pela LLM (ChatGPT). Apresentação dos certificados já calculados.
    _linhas = []
    _certificados = []
    for (_N, _regenera, _algoritmo), _r in resultados_comparacao.items():
        if _regenera or _N > 3 or _algoritmo == "Spacer":
            continue
        _linhas.append({
            "N": _N, "Algoritmo": _algoritmo, "Resultado": _r["resultado"],
            "Estado": _r["estado_normalizado"], "e_modelo": _r.get("modelo_valido"),
            "e_invariante": _r.get("invariante_valido"),
            "BFS": _r["concordancia_bfs"], "Complementado": _r.get("complementado")
        })
        if _r["invariante"] is not None:
            _certificados.append(
                f"**{_algoritmo}, N={_N} — invariante no SFOTS**\n\n"
                f"```lisp\n{_r['invariante'].sexpr()}\n```"
            )
    mo.vstack([
        mo.md("### 3.4. Resultados e invariantes\n\n"
              "Resultados reutilizados da comparação da secção 5.4; "
              "não se repetem os algoritmos."),
        mo.ui.table(_linhas, selection=None) if _linhas else
            mo.md("A iniciar pela comparação da secção 5.4."),
        mo.md("\n\n".join(_certificados))
    ])


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    **Observação histórica.** Para N=2 e N=3, os interpolantes provaram segurança
    no par (0,1), sem complementação. O grupo confirmou por enumeração que esses
    certificados representavam exatamente os estados acessíveis. Tal igualdade
    não é necessária: basta um invariante indutivo que exclua E. A tabela anterior
    apresenta os certificados efetivamente obtidos na execução atual.
    """)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## 4. Análise da variante com regeneração do testemunho

    ### 4.1. Verificação de insegurança

    A quinta regra de `anel(N, regenera=True)` permite criar um testemunho quando
    um processo está à espera e não o possui, mesmo que outro processo já o tenha.
    A unicidade deixa de estar garantida. Verificamos a insegurança reutilizando
    os resultados do PDR e dos interpolantes da secção 5.4.
    """)


@app.cell
def _(mo, resultados_comparacao):
    # Código gerado pela LLM (ChatGPT). Resultados já calculados, sem novas execuções.
    _linhas = [
        {"N": _N, "Algoritmo": _algoritmo, "Resultado": _r["resultado"],
         "Estado": _r["estado_normalizado"], "BFS": _r["concordancia_bfs"],
         "(n,m)": f"({_r['n']},{_r['m']})" if _algoritmo == "Interpolantes" else None}
        for (_N, _regenera, _algoritmo), _r in resultados_comparacao.items()
        if _regenera and _N <= 3 and _algoritmo != "Spacer"
    ]
    mo.ui.table(_linhas, selection=None) if _linhas else mo.md(
        "A iniciar pela comparação da secção 5.4."
    )


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ### 4.2. Bounded Model Checking (BMC)

    Procuramos um traço de erro de comprimento k através da fórmula

    $$Q_k=I(X_0)\land\bigwedge_{i=0}^{k-1}T(X_i,X_{i+1})\land E(X_k).$$

    Testamos k=0,...,K por ordem crescente. A primeira consulta `sat` fornece um
    traço de comprimento mínimo; se todas forem `unsat`, devolvemos `None`.
    O solver incremental mantém o prefixo de transições, usando `push` e `pop`
    para o predicado de erro. Validamos o traço pelas regras operacionais e a
    minimalidade pela BFS.

    *Implementação desenvolvida com auxílio da LLM (ChatGPT).*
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
    _linhas = []
    for _N in (2, 3):
        _traco = bmc(anel(_N, regenera=True), 10)
        assert _traco is not None, "Não foi encontrado um traço de erro."
        assert _traco[0] == estado_inicial(_N)
        assert erro_estado(_traco[-1], _N)
        _linhas.append({"N": _N, "Passo": 0, "Regra": "Inicialização",
                        "Processo": "—", "Estado": formatar_estado(_traco[0], _N)})

        for _i, (_atual, _seguinte) in enumerate(zip(_traco, _traco[1:]), start=1):
            _regras = [
                (_regra, _processo) for _regra, _processo, _estado
                in sucessores(_atual, _N, regenera=True) if _estado == _seguinte
            ]
            assert _regras, f"Transição inválida no passo {_i}"
            _regra, _processo = _regras[0]
            _linhas.append({"N": _N, "Passo": _i, "Regra": _regra,
                            "Processo": str(_processo),
                            "Estado": formatar_estado(_seguinte, _N)})

        # Minimalidade e casos sem contraexemplo dentro do limite.
        assert len(_traco) - 1 == bfs(_N, regenera=True)["distancia_erro"]
        assert bmc(anel(_N), 10) is None
        assert bmc(anel(_N, regenera=True), 4) is None

    mo.vstack([
        mo.md("### 4.3. Traços de erro mínimos (triplos w,c,t)"),
        mo.ui.table(_linhas, selection=None, page_size=len(_linhas)),
        mo.md("**Validação operacional, minimalidade por BFS e testes de ausência "
              "de contraexemplos dentro do limite: OK.**")
    ])


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    **Discussão.** Nas experiências para N=2 e N=3, o PDR e os interpolantes
    confirmaram a insegurança. O BMC encontrou traços mínimos de cinco transições,
    validados pela BFS. A regeneração cria um segundo testemunho e permite a
    entrada de dois processos na secção crítica. Os resultados dos verificadores
    apresentados acima provêm da comparação centralizada.
    """)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## 5. Comparação experimental

    ### 5.1. Simplificação da tradução para LIA

    A tradução original (A) utiliza substituição direta. Avaliámos duas variantes:
    B, substituindo equivalências booleanas por igualdades inteiras; C, acrescentando
    igualdades a zero em vez de negações de igualdades a um. No domínio binário,

    $$((\widehat v'=1)\leftrightarrow(\widehat v=1))\equiv(\widehat v'=\widehat v),$$

    $$\neg(\widehat v=1)\equiv(\widehat v=0).$$

    **Experiência histórica:** foram efetuadas 24 verificações de equivalência
    (A/B e A/C, três ramos, N=2 e N=3, ambas as variantes), todas com sucesso.
    Para N=3 sem regeneração, realizámos uma execução por versão, com generalização
    e MBP ativadas, 10 frames e 600 obrigações. O tempo inclui tradução, resolução,
    extração e validação.

    | Versão | Resultado | Tempo (s) | Frames | Obrigações |
    |---|---|---:|---:|---:|
    | A | sat | 92,0863 | 7 | 303 |
    | B | sat | 47,3805 | 8 | 168 |
    | C | sat | 45,1911 | 8 | 162 |

    Todos os certificados foram validados por `e_modelo` e `e_invariante`.
    Adotámos C pela simplicidade e pela redução observada do tempo (50,9%) e das
    obrigações (46,5%) face a A, sem generalizar a partir de uma única medição.
    Após a integração, outra execução com 300 obrigações concluiu para N=3 em
    31,0104 s (7 frames, 123 obrigações; tempo de `resolve`).

    A implementação definitiva mantém as restrições de domínio e os testes de
    equivalência da tradução ao SFOTS. O PDR original não foi alterado. As variantes
    experimentais A/B/C foram retiradas do notebook final; esta tabela preserva o
    registo histórico e não é recalculada pela comparação.

    *Implementação e análise com auxílio da LLM (ChatGPT).*
    """)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ### 5.2. Verificação através do Spacer

    Utilizamos o mesmo CFA simplificado do PDR e a função `spacer` de
    [pdr_lia.py](https://github.com/jmvalenca/LC/blob/main/cap4/pdr_lia.py).
    Ao contrário do cálculo de interpolantes, entregamos ao solver o sistema
    completo de CHCs, com um predicado desconhecido $P_\ell$ por local:

    $$\forall X\,(\top\Rightarrow P_{\mathrm{system}}(X))$$

    $$\forall X,X'\,(P_\ell(X)\land\tau_{\ell,\ell'}(X,X')\Rightarrow P_{\ell'}(X'))$$

    $$\forall X\,(P_{\mathrm{error}}(X)\Rightarrow\bot).$$

    Se devolver `sat`, extraímos o predicado do local `do`, convertemos para o SFOTS
    original e validamos por `e_modelo` e `e_invariante`. A única adaptação à função
    do docente permite recolher as estatísticas do solver.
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


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ### 5.3. Metodologia experimental

    Cada comparação executa uma vez cada algoritmo por instância, para N=2,3,4,
    com e sem regeneração. Os parâmetros são iguais em todas as dimensões:

    | Método | Limites |
    |---|---|
    | PDR | 10 frames, 600 obrigações; generalização e MBP ativadas |
    | Interpolantes | Só m; 10 iterações principais, 8 por majorante; 10 s por consulta SMT/CHC e eliminação de quantificadores |
    | Spacer | 10 s de timeout do solver |

    Medimos com `perf_counter` o tempo total de cada método, incluindo tradução,
    resolução, extração e validação, mas excluindo a criação do SFOTS, BFS,
    medição da dimensão do invariante e apresentação dos dados.
    A dimensão é o número de nós distintos da AST do invariante simplificado
    na representação booleana do SFOTS.

    Registamos os contadores específicos sem os equiparar. O valor de 300 s é uma
    referência de paragem após execução, não um timeout rígido. Terminamos a
    dimensão em curso e não avançamos se houver falha de validação, discordância,
    resultado inconclusivo ou tempo superior à referência. Para N<=3 comparamos
    com a BFS; verificamos a concordância dos três algoritmos em cada instância.

    O botão inicia a única comparação. As secções 3 e 4 consultam os resultados
    obtidos sem voltar a executar os algoritmos. Os valores históricos são
    identificados separadamente; não correspondem necessariamente à execução atual.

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
):
    # Código gerado pela LLM (ChatGPT).
    # Única execução dos verificadores. As células de apresentação apenas leem os resultados.
    resultados_comparacao = {}
    concordancias_comparacao = {}

    if executar_comparacao.value:
        for _N in (2, 3, 4):
            _parar = False
            for _regenera in (False, True):
                _S = anel(_N, regenera=_regenera)
                _seguro_bfs = not bfs(_N, regenera=_regenera)["erros"] if _N <= 3 else None
                _estados, _validacoes_bfs = [], []

                for _algoritmo in ("PDR", "Interpolantes", "Spacer"):
                    _inicio = perf_counter()
                    if _algoritmo == "PDR":
                        _r = executar_pdr(_S, max_passos=600)
                    elif _algoritmo == "Interpolantes":
                        _r = itp_mc(_S)
                    else:
                        _r = executar_spacer(_S)
                    _tempo = perf_counter() - _inicio

                    # Os wrappers validam os certificados; não repetir os testes.
                    _valido = None
                    if _r["resultado"] in ("sat", "safe"):
                        _valido = (
                            _r["invariante"] is not None and _r["invariante_valido"] is True
                            and (_algoritmo == "Interpolantes" or _r["modelo_valido"] is True)
                        )
                        _estado = "Seguro" if _valido else "Invariante inválido"
                    elif _r["resultado"] in ("unsat", "unsafe"):
                        _estado = "Inseguro"
                    else:
                        _estado = "Inconclusivo"

                    _bfs_ok = None
                    if _seguro_bfs is not None and _estado in ("Seguro", "Inseguro"):
                        _bfs_ok = (_estado == "Seguro") == _seguro_bfs
                    _estados.append(_estado)
                    _validacoes_bfs.append(_bfs_ok)

                    resultados_comparacao[_N, _regenera, _algoritmo] = {
                        **_r, "tempo_total": _tempo, "estado_normalizado": _estado,
                        "dimensao_invariante": dimensao_invariante(_r["invariante"]) if _valido else None,
                        "invariante_validado": _valido, "concordancia_bfs": _bfs_ok
                    }
                    if _tempo > 300:
                        _parar = True

                # Distinguir discordância, certificado inválido e resultado inconclusivo.
                _conclusivos = {e for e in _estados if e in ("Seguro", "Inseguro")}
                if "Invariante inválido" in _estados:
                    _concordancia = "Certificado inválido"
                elif False in _validacoes_bfs:
                    _concordancia = "Discordância com a BFS"
                elif len(_conclusivos) > 1:
                    _concordancia = "Discordância"
                elif "Inconclusivo" in _estados:
                    _concordancia = "Inconclusivo"
                else:
                    _concordancia = "Concordância"
                concordancias_comparacao[_N, _regenera] = _concordancia
                if _concordancia != "Concordância":
                    _parar = True

            if _parar:
                break

    mo.md("**Comparação executada.**" if resultados_comparacao else
          "Carregue no botão para iniciar a comparação.")
    return concordancias_comparacao, resultados_comparacao


@app.cell
def _(concordancias_comparacao, mo, resultados_comparacao):
    # Código gerado pela LLM (ChatGPT). Apresentação da comparação centralizada.
    _linhas = []
    _spacer_certificados = []
    for (_N, _regenera, _algoritmo), _r in resultados_comparacao.items():
        if _algoritmo == "PDR":
            _contadores = f"Frames={_r['frames']}; obrigações={_r['obrigacoes']}"
        elif _algoritmo == "Interpolantes":
            _contadores = (f"({_r['n']},{_r['m']}); it.={_r['iteracoes']}; "
                           f"maj.={_r['iteracoes_maj']}")
        else:
            _stats = _r["estatisticas"]
            _contadores = (f"Prof.={_stats.get('SPACER max depth', 'N/D')}; "
                           f"gen.={_stats.get('SPACER inductive gen', 'N/D')}")
            if _r["invariante"] is not None and _N <= 3:
                _spacer_certificados.append(
                    f"**Spacer, N={_N} — invariante no SFOTS**\n\n"
                    f"```lisp\n{_r['invariante'].sexpr()}\n```"
                )
        _linhas.append({
            "N": _N, "Reg.": "Sim" if _regenera else "Não", "Algoritmo": _algoritmo,
            "Resultado": _r["resultado"], "Estado": _r["estado_normalizado"],
            "Tempo (s)": round(_r["tempo_total"], 4), "Contadores": _contadores,
            "AST": _r["dimensao_invariante"], "e_modelo": _r.get("modelo_valido"),
            "e_invariante": _r.get("invariante_valido"), "BFS": _r["concordancia_bfs"],
            "Motivo": _r.get("motivo") if _r["estado_normalizado"] == "Inconclusivo" else None
        })

    _principal = [r for r in _linhas if r["N"] <= 3]
    _escala = [r for r in _linhas if r["N"] > 3]
    _concordancias = [
        {"N": n, "Reg.": "Sim" if reg else "Não", "Verificação": estado}
        for (n, reg), estado in concordancias_comparacao.items()
    ]
    _completos = [n for n in (2, 3, 4) if all(
        concordancias_comparacao.get((n, reg)) == "Concordância" for reg in (False, True)
    )]
    if _linhas:
        _resumo = (f"Maior N testado: {max(r['N'] for r in _linhas)}. "
                   f"Maior N com concordância completa nas duas variantes: "
                   f"{max(_completos) if _completos else 'nenhum'}.")
    else:
        _resumo = "Sem resultados nesta sessão. Execute a comparação acima."

    mo.vstack([
        mo.md("### 5.4. Resultados da comparação\n\n**Comparação principal (N=2,3)**"),
        mo.ui.table(_principal, selection=None, page_size=12) if _principal else mo.md("Sem resultados."),
        mo.md("**Escalabilidade (N=4)**"),
        mo.ui.table(_escala, selection=None, page_size=6) if _escala else mo.md("Não testado nesta sessão."),
        mo.md("**Concordância automática**"),
        mo.ui.table(_concordancias, selection=None) if _concordancias else mo.md("Sem resultados."),
        mo.md(_resumo),
        mo.md("\n\n".join(_spacer_certificados))
    ])


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ### 5.5. Discussão

    Nas comparações efetuadas durante o desenvolvimento, os três métodos concordaram
    para N=2 e N=3, incluindo a comparação com a BFS. O Spacer apresentou os menores
    tempos e os certificados mais pequenos na primeira comparação. O PDR e os
    interpolantes evidenciaram um aumento do custo à medida que N cresceu.

    **Escalabilidade:** na primeira comparação, para N=4, os interpolantes devolveram
    `unknown` sem regeneração (10 iterações principais, 74 do majorante), mas `unsafe`
    com regeneração. Numa nova execução devolveram `unknown` nas duas variantes:
    limite de iterações na original e impossibilidade de eliminar quantificadores
    na regeneração. Não se demonstrou que a segunda falha tenha sido causada por
    um timeout. Uma resposta inconclusiva não contradiz uma prova de outro método.

    N=3 foi a maior dimensão histórica com concordância conclusiva nas duas variantes;
    N=4 foi o limite testado. A tabela anterior verifica automaticamente estes
    critérios para a execução atual, que pode produzir resultados diferentes.

    Os contadores (frames e obrigações, pares e iterações do majorante, profundidade
    e generalização indutiva do Spacer) não têm o mesmo significado. A dimensão da
    AST mede a representação sintática, não a força lógica de um invariante.
    Os limites internos não são equivalentes e 300 s não é um timeout do PDR.
    Uma execução por instância e comparação não permite estabelecer uma vantagem
    estatística geral. Não foram efetuadas repetições sistemáticas.

    *Discussão elaborada com auxílio da LLM (ChatGPT), a partir das execuções do grupo.*
    """)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## 6. Conclusão

    O SFOTS parametrizado foi validado pela representação operacional e pela BFS.
    A k-indução revelou contraexemplos indutivos inacessíveis, sendo suficiente
    para N=2 com k=5 e traços simples. O PDR e os interpolantes demonstraram a
    segurança para N=2 e N=3, com certificados validados independentemente.
    Na variante com regeneração, o BMC encontrou traços mínimos de cinco transições.
    A tradução para LIA foi simplificada e os três métodos comparados até N=4,
    identificando limitações de escalabilidade. As conclusões referem-se às
    instâncias verificadas, não a uma prova paramétrica para todos os N.

    *Conclusão elaborada com auxílio da LLM (ChatGPT).*
    """)


@app.cell
def _(mo, z3):
    # Código gerado pela LLM (ChatGPT). Ambiente efetivo e reprodução.
    import platform as _platform
    from importlib.metadata import version as _version
    _marimo = _version("marimo")
    _z3 = _version("z3-solver")
    mo.md(f"""
    ## 7. Reprodução

    Ambiente desta execução: {_platform.platform()}; Python {_platform.python_version()};
    Marimo {_marimo}; z3-solver {_z3} (Z3 {z3.get_version_string()}).

    Após obter o [repositório](https://github.com/Tiago-M90/LC-TP3.1),
    instalar as mesmas versões das dependências:

    ```bash
    python -m pip install marimo=={_marimo} z3-solver=={_z3}
    python -m marimo edit anel_testemunho.py
    ```

    As restantes bibliotecas pertencem à biblioteca padrão do Python.
    Executar as células e carregar uma vez no botão da secção 5 para calcular os
    resultados. Não foram configuradas sementes explícitas; mantemos as predefinições
    do solver. Os tempos e certificados podem variar entre execuções.
    A tabela histórica A/B/C não é recalculada. Exportar o PDF após executar a
    comparação, verificando que corresponde à sessão atual.
    """)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## 8. Utilização de ferramentas LLM e referências

    O ChatGPT apoiou a formulação, implementação, testes, análise e redação.
    O grupo selecionou as estratégias, tomou as decisões de implementação e executou
    as experiências, comunicando os resultados observados. A revisão final da
    estrutura e da apresentação foi também realizada com auxílio da LLM.

    | Componente | Contribuição da LLM |
    |---|---|
    | SFOTS | `anel`, `preservar`, `clone`, `instanciar`, formulação e testes |
    | Validação operacional | `sucessores`, `estado_inicial`, `erro_estado`, `fixar_estado`, `verificar_equivalencia`, `bfs` |
    | k-indução | `k_inducao`, `formatar_estado`, testes e apresentação |
    | Invariantes | `e_invariante` e respetivos testes |
    | PDR | `para_cfa`, `para_booleano`, `executar_pdr`, tradução e validação |
    | Interpolantes | `itp_mc`, `tem_quantificadores`, `sem_quantificadores`, `consulta_unsat`, `interpolante_chc`, complementação |
    | BMC | `bmc`, validação operacional dos traços e testes |
    | Simplificação LIA | Versões A/B/C, equivalências e integração definitiva |
    | Spacer | Recolha de estatísticas em `spacer` e `executar_spacer` |
    | Comparação | `dimensao_invariante`, botão, medição, validação, apresentação e reestruturação |
    | Relatório | Formulações, discussões, limitações, conclusão e reprodução |

    **Código do docente:** `mbp`, `literais`, `conj`, `CFA`, `Limite`, `PDR` e
    `e_modelo` de [pdr_lia.py](https://github.com/jmvalenca/LC/blob/main/cap4/pdr_lia.py);
    `free_vars` e `interpolate` de [cap4_3_chc_exemplos.py](https://github.com/jmvalenca/LC/blob/main/cap4/cap4_3_chc_exemplos.py).
    O algoritmo `itp_mc` adapta [cap4_1_mc_interpolantes.py](https://github.com/jmvalenca/LC/blob/main/cap4/cap4_1_mc_interpolantes.py);
    `spacer` foi adaptada apenas para devolver estatísticas. Consultámos também
    [cap4_1_interpolantes_invariantes.py](https://github.com/jmvalenca/LC/blob/main/cap4/cap4_1_interpolantes_invariantes.py)
    e [cap3_inducao.py](https://github.com/jmvalenca/LC/blob/main/cap3/cap3_inducao.py).

    **Documentos:** enunciado do TP3 — Exercício 1; Lógica Computacional 2026/2027 —
    Trabalhos Práticos; DocumentoLLM.pdf; materiais dos Capítulos 3 e 4 da disciplina.

    **Diálogos LLM (código complementar):**

    - [Diálogo de desenvolvimento](https://chatgpt.com/share/6b109e01-098c-83eb-8f66-5c52b6ddefd9)
    """)


if __name__ == "__main__":
    app.run()
