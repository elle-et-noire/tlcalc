### A Pluto.jl notebook ###
# v1.1.0

using Markdown
using InteractiveUtils

# This Pluto notebook uses @bind for interactivity. When running this notebook outside of Pluto, the following 'mock version' of @bind gives bound variables a default value (instead of an error).
macro bind(def, element)
    #! format: off
    return quote
        local iv = try Base.loaded_modules[Base.PkgId(Base.UUID("6e696c72-6542-2067-7265-42206c756150"), "AbstractPlutoDingetjes")].Bonds.initial_value catch; b -> missing; end
        local el = $(esc(element))
        global $(esc(def)) = Core.applicable(Base.get, el) ? Base.get(el) : iv(el)
        el
    end
    #! format: on
end

# ╔═╡ ddbaa182-159b-8201-c267-e9b8cbd74d14
begin
  import Pkg
  Pkg.activate(@__DIR__)
  import Oscar: QQ, evaluate, laurent_polynomial_ring
  include(joinpath(@__DIR__, "tl.jl"))
  using .TL
  diagram(xs...) = Markdown.MD([Markdown.Code(sprint(draw, xs...))])
end

# ╔═╡ 9ac716d0-6084-7ad1-b9bc-6f5c1e68dfdb
md"""
# Temperley–Lieb 代数の図式計算

初回はリポジトリのルートで `julia --project=. -e 'using Pkg; Pkg.instantiate()'` を実行して、Oscar と Pluto を用意してください。
"""

# ╔═╡ b6a1376a-7c73-f242-7d67-ef6aea1294b6
md"""
## 図を貼り合わせる

`TL.gendgm(4, 1)` は左右それぞれの 1 番と 2 番を結ぶ生成図です。`draw(g, h)` は境界の点数が合う図を `●` で区切って表示し、`draw(io, g, h)` で出力先を指定できます。図の積は `Dgm` 型で、`loops` と `hoops` に可縮・非可縮ループの個数を保持します。`○ × 2` は可縮ループ 2 個です。
"""

# ╔═╡ d85c7b77-0acc-9ec5-1639-80cbbb75316f
g1 = TL.gendgm(4, 1)

# ╔═╡ 766637a2-d55b-c834-8e14-87506b2537c6
diagram(g1, g1)

# ╔═╡ 9b526116-3061-cdcc-a3ea-ef165e36ca53
begin
  product = g1 * g1
  (; same_arcs=product.arcs == g1.arcs, product.loops, triple_loops=(product * g1).loops)
end

# ╔═╡ a2ba3da3-1c85-2828-0b6d-1cb55b9f8033
md"スライダーで可縮ループ1個の重み `δ` を変えて、`e1^2 = δ * e1` を確かめます。代数 `T` ではこの重みを `T.loopwt` で読み出せます。"

# ╔═╡ a11d9366-7982-9542-aa4e-77f658ee2fef
@bind δ_input html"<input type=range min=-2 max=2 value=2 aria-label='可縮ループの重み δ'>"

# ╔═╡ 4d70d568-7dcf-c415-13e4-68f656b8bab9
begin
  δ = Int(coalesce(δ_input, 2))
  T = Alg(4, δ)
  e1, e2 = gen(T, 1), gen(T, 2)
  (; T.loopwt, relation=e1^2 == δ * e1, evaluation=T(product) == e1^2)
end

# ╔═╡ 5aac7969-ce72-4b3c-b456-db66175c2a4b
md"""
## 正規形から貫通線を数える

平面 `Alg(n)` の元は、既定では Jones 正規形で表示されます。`sprint(show, x; context=:tl_normal_form => :defect)` は中央因子を括弧で囲みます。括弧内の生成元が `c` 個なら、貫通線（defect）は `n − 2c` 本です。

上側と下側の弧の右端を、それぞれ昇順に並べた列を `a` と `b` とします。中央の弧の右端は `m_c = min(a_c, b_c)` から始め、`m_j = min(a_j, b_j, m_{j+1} − 2)` で右から順に決めます。中央因子は `e_{m₁−1} * ⋯ * e_{m_c−1}` です。

Julia REPL の自動表示は `Base.active_repl.options.iocontext[:tl_normal_form] = :defect` で切り替えます。既定の表示に戻すには `:jones` を設定します。
"""

# ╔═╡ 17d32ca9-63ae-4ca3-84d0-c32a63c9c063
let
  _, e2, e3, e4 = gens(Alg(5, 2))
  x = e2 * e4 * e3
  (; jones=sprint(show, x), defect=sprint(show, x; context=:tl_normal_form => :defect))
end

# ╔═╡ 48221e1b-4652-c302-2268-b476fd1e0fcf
md"""
## 標準加群に作用させる

幅 `n` の代数 `T` に対し、`W = Std(T, d)` は貫通線 `d` 本の標準加群です。`0 ≤ d ≤ n` かつ `n - d` は偶数です。`W("()||")` の `()` は弧、`|` は貫通線です。`basis(W)` は状態の基底、`dim(W)` はその個数を返します。
"""

# ╔═╡ 6bf6b212-8450-2cb9-8420-b5c33d83b863
begin W = Std(T, 2); v = W("()||") end

# ╔═╡ 293c0a8d-6429-5bb3-485a-9b2bbaa2297d
diagram(e2, v)

# ╔═╡ 811cef65-1cad-a198-2c8f-cf949a40e6b2
e2 * v

# ╔═╡ 804ed147-5c0a-a966-78e0-ea7ee0b60514
md"行列の第 `j` 列は `basis(W)[j]` に `e2` を作用させた結果です。"

# ╔═╡ f5cc4d7a-9828-b70b-1ea5-53e75359a8da
matrix(W, e2)

# ╔═╡ 8c7473a1-b993-6daf-466a-87a1d7dd557c
md"""
## グラム形式と商

`gram(W)` はグラム行列です。`rad(W)` は右核の基底を加群の元で返します。`Q = quot(W)` は根基による商で、`Q(v)` は商での列座標、`matrix(Q, x)` は商での作用行列です。`rad` と `quot` は厳密体上で使います。
"""

# ╔═╡ 9bf2b4e2-7914-40ef-f381-5691c0103279
gram(W)

# ╔═╡ 772ab47f-3749-0db5-8b56-56a236a96977
let Q = quot(W)
  (; δ, dim_W=dim(W), radical=rad(W), dim_Q=dim(Q), coordinates=Q(v), action=matrix(Q, e2))
end

# ╔═╡ c0521675-0c6d-40a8-abdd-7bcd11636c04
md"`hombasis(T, V, W)` は、`gens(T)` の作用と両立する `V` から `W` への写像の基底を厳密体上の行列で返します。`hombasis(V, W)` は `V` から決まる平面・affine 代数を使います。`δ = 0` にすると、貫通線 4 本の加群からの写像が 1 本現れ、その像が `rad(W)` を張ります。"

# ╔═╡ b5887570-50eb-4271-8f5f-ec306ade57ee
hombasis(Std(T, 4), W)

# ╔═╡ dd8f499a-2390-40d0-a39d-fcb46480a663
md"""
## 図を組み立てる

`TL.Dgm{m,n}` の点は左を `1:m`、右を `m+1:m+n` と上から数えます。弧は `(始点, 終点, 巻き数)` で、円環図で下端から上端へ切れ目を越える向きが正です。`g'` は左右を反転し、`g ⊗ h` は平面図 `g` の下に `h` を重ねます。係数付きの射を `⊗` で重ねるときは係数環と `δ` をそろえます。
"""

# ╔═╡ 5ca1208b-3d4f-4809-8b3b-4f41f5bf5e93
let g = TL.Dgm{2,2}([(1, 2, 0), (3, 4, 0)])
  cap, cup = TL.cut(g)
  (; dgms=TL.dgms(2, 2), generator=g == TL.gendgm(2, 1), reflected=g', reassembled=cap * cup == g, stacked=g ⊗ TL.iddgm(1))
end

# ╔═╡ a8f667c0-32fc-4b38-a3f5-0f8690982ba2
md"""
## 射と代数

`Hom(m, n, δ)` は右 `n` 点から左 `m` 点への平面の射空間です。`Hom(m, n, T)` は平面・affine の種別と `δ` を引き継ぎます。第 4 引数で `true`（affine）または `false`（平面）を選べます。`Alg(n, δ)` は `Hom(n, n, δ)` です。`δ` を省略すると有理関数体の変数になり、整数・有理数を渡すと係数環は `QQ` になります。

`H = Hom(m, n, T)` に `m` 文字・貫通線 `n` 本の括弧列を渡すと、左にその状態を持つ射を作れます。`H(g, c)` は図 `g` に係数 `c` を付け、可縮ループを `δ` で評価します。`T(c)` は代数 `T` の単位元の `c` 倍です。`base_ring(T)` は係数環、`terms(x)` は非ゼロの `図 => 係数` の一覧を返します。平面の射空間は `basis(H)` と `dim(H)` で基底と次元を取得できます。
"""

# ╔═╡ e6d28d01-e7b3-41ac-81fd-91ff99f4e4e9
let cap = Hom(2, 0, 2)("()")
  (; open=cap * cap', closed=cap' * cap)
end

# ╔═╡ cd2d3792-a8e3-4181-a3fe-38f78f401dc7
let T = Alg(4)
  e1, e2 = gens(T)
  x = e1+2*e2
  y = x*e1
  (; ring=base_ring(T), dimension=dim(T), terms=terms(y), reflection=y' == e1'*x')
end

# ╔═╡ cec833a0-9a0f-45ce-83ac-9ced9a98264c
md"射を標準加群に作用させると、射の左端の点数が出力幅になります。`W(x)` は同じ境界サイズの射 `x` を状態へ写します。"

# ╔═╡ e8a3f852-f9ca-4895-bdfa-efb5e7a898df
let T = Alg(4, 2), W = Std(T, 2)
  s, t = TL.half.(("()||", "|()|"))
  x = Hom(4, 2, T)("||()")'
  (; transported=T(TL.transdgm(s, t)) * W(s), projection=W(x'), matrix=matrix(W, x))
end

# ╔═╡ c945f49f-ff6f-4d45-96c9-6b9157258d45
md"""
## Affine・periodic 代数と生成元

`tlgens(T)` は局所 TL 生成元 `eᵢ` を添字順に返します。平面では `e₁` から `eₙ₋₁`、幅 `n ≥ 2` の円筒上では周期境界をまたぐ `eₙ` までです。`E(T)` と `F(T)` はそれぞれ偶数・奇数添字の局所生成元の積で、空積は単位元です。

正の幅の `A = AAlg(n, δ)` は純粋な並進を含みます。`shift(A, s)` は `s` サイトの並進で、`s` の既定値は 1 です。`shift(n, s)` は同じ並進を係数なしの図として返します。`P = PAlg(n, δ)` は局所生成元で生成する部分代数です。`P(x)` は `A` の元の各図が周期部分代数に属するときに変換でき、`A(P(x))` で戻せます。`dim(A)` と幅 2 以上の `dim(P)` は `Inf` です。幅 0・1 の `PAlg` は `basis(P) == [one(P)]` の 1 次元です。 [論文 §2](https://arxiv.org/html/2302.12782#S2)

正の幅の `AAlg` と `UAAlg` の `gens(T)` は局所生成元の末尾に `shift(T)` と `shift(T, -1)` をこの順で加えます。`Alg`、`PAlg`、`UPAlg` では `gens(T) == tlgens(T)` です。幅 0・1 の局所生成元の一覧は空で、幅 0 の `AAlg` の `gens` は非可縮ループ 1 個の図を唯一の要素として返します。`gen(T, i)` は `gens(T)` の `i` 番目です。
"""

# ╔═╡ 881bfdcb-9254-4fbc-b723-b5b7a4d2bbb6
let A = AAlg(4, 2), P = PAlg(4, 2)
  (; affine=gens(A), periodic=gens(P), indexed_rotations=(gen(A, 5), gen(A, 6)), round_trip=A(P(gen(A, 4))) == gen(A, 4))
end

# ╔═╡ a147ed21-a661-47ca-a084-064a51d2cc22
md"""
## 巻きを評価する有限次元の商

正の幅の `UAAlg` と `UPAlg` は、それぞれ `AAlg` と `PAlg` の商です。`basis(T)` は簡約後の図式基底、`matrix(T, x)` はその基底での左掛け算を返します。`T(x)` は元の代数からの商写像です。対応する `UPAlg` から `UAAlg` へも、周期側の関係を満たす重みなら同じ書き方で移せます。例えば `α=0` のとき、周期側で残る非可縮ループ 1 個の図は affine 側でゼロになります。

- 偶数幅の `α` 型は一周の巻きを除きます。非可縮ループは `UAAlg` で 1 個を `α`、`UPAlg` で 2 個を `α^2` で評価します。`α` の既定値は `δ` です。
- `γ` 型は奇数幅で既定、偶数幅では `γ` を指定して選びます。巻きの 1 周を `γ` で評価し、奇数幅の `UPAlg` のみ 2 周を `γ^2` で評価します。貫通線のない図はゼロになります。`γ` は可逆元で既定値は 1 です。巻きの正方向は `shift(n, -1)` の向きです。 [論文 §3.1](https://arxiv.org/html/2302.12782#S3.SS1)
"""

# ╔═╡ 7f35dc2a-c8a3-4e0a-b91c-a378608780f2
let A = AAlg(4, 2), T = UPAlg(4, 2; α=3), U = UAAlg(3, 2; γ=2)
  e = T(gen(A, 4))
  (; dim=dim(T), basis_size=length(basis(T)), regular_size=size(matrix(T, e)), module_size=size(matrix(Std(T, 2), e)),
     loop_relation=E(T)*F(T)*E(T) == 9*E(T), full_turn=shift(U, -3) == 2*one(U))
end

# ╔═╡ 20bba98f-ce14-49d4-85ee-a7b46c67ed64
md"""
## affine 版の標準加群

`Std(T, d; affwt)` で、`W.affwt` は `d=0` なら非可縮ループの重み、`d>0` なら可逆なツイスト `ρ` です。`AAlg` と `PAlg` では `d=0` の既定値は `δ`、`d>0` では 1 です。`d>0` のグラム形式はツイスト `1/ρ` の加群と `ρ` の加群を組にします。平面の `Alg` では `affwt` を省きます。

商の標準加群には次の条件があります。

- `d=0` は `α` 型で、`UAAlg` では `affwt == α`、`UPAlg` では `affwt^2 == α^2` が必要です。既定値は `α` です。
- `d>0` では `α` 型で `ρ^d == 1`、`γ` 型で `ρ^d * γ == 1` が条件です。奇数幅の `UPAlg` では後者の左辺の二乗を 1 とし、`UPAlg` の `d=n` では可逆性だけが条件です。`ρ` の既定値は 1 で、`d=1` の `UAAlg` と幅 3 以上の `UPAlg` では `inv(γ)` です。 [論文 §3.2](https://arxiv.org/html/2302.12782#S3.SS2)
"""

# ╔═╡ 76f1cc18-e86e-49f5-b059-61126d7e7514
let T = Alg(4, 2), A = AAlg(4, 2)
  U, V = shift(A), Std(A, 2; affwt=2)
  s = V(")||(")
  (; embedded=A(gen(T, 1)), seam_action=gen(A, 1) * s, full_turn=U^4 * s == 4 * s)
end

# ╔═╡ 41ac4184-2077-4eeb-939e-b89c8b4079f6
let W0 = Std(AAlg(2, 2), 0; affwt=3)
  g = TL.gendgm(2, 1)
  p = g*g*TL.half(")(")
  (; p.loops, p.hoops, projection=W0(p))
end

# ╔═╡ fb2af2e1-f31e-4adb-86e5-f31228693381
let A = AAlg(3, 3), T = UPAlg(3, 3; γ=2)
  V, W = Std(T, 1), Std(T, 1; affwt=-1//2)
  (; default_twist=V.affwt, periodic_maps=length(hombasis(T, V, W)), affine_maps=length(hombasis(A, V, W)))
end

# ╔═╡ dea96968-0488-47c0-b979-085918bdf9c7
md"""
## トレース・射影子・中心元

`tr(x, w)` は閉じた図の可縮ループを `δ`、非可縮ループを `w` で評価します。`w` の既定値は `α` 型では `α`、それ以外は `δ` です。商の関係と整合しない評価は `ArgumentError` になります。`tr(W, x)` と `tr(W, M)` は加群や根基による商での作用行列・与えた行列のトレースです。 [論文 §6.3](https://arxiv.org/html/2302.12782#S6.SS3)

`jw(T, m)` は平面 `T = Alg(n, δ)` の左 `m` 本に作用する Jones–Wenzl 射影子です。`0 ≤ m ≤ n` で既定値は `n` です。漸化式 `U_0 = 1`、`U_1 = δ`、`U_{k+1} = δ U_k − U_{k-1}` の `U_1` から `U_{m-1}` までが可逆である必要があります。`jw(T)` は `UAAlg` と `UPAlg` にも使え、厳密体上の線形方程式で局所生成元を消す射影子を求めます。`UAAlg` では全回転セクターを合わせた射影子になり、解がなければ `ArgumentError` です。

`centralF(n, q)` は `Alg(n, q + inv(q))` の中心元を返します。 [Ridout–Saint-Aubin, Appendix A](https://archive.intlpress.com/site/pub/files/_fulltext/journals/atmp/2014/0018/0005/ATMP-2014-0018-0005-a001.pdf)
"""

# ╔═╡ c9f77229-77b0-4d19-ba34-3748137ee137
let A = AAlg(2, 2), U = shift(A), W = Std(A, 2)
  (; markov=tr(U), weighted=tr(U, 3), module_trace=tr(W, U))
end

# ╔═╡ a8e1bcc8-071f-4d79-82c6-7f78ca8a450d
let T = Alg(3, 2), p = jw(T, 2), U = UAAlg(4, 3; α=2)
  (; embedded=p == jw(Alg(2, 2)) ⊗ one(Alg(1, 2)), idempotent=p^2 == p,
     affine_trace=tr(jw(U)))
end

# ╔═╡ 6801a1ba-fbe4-4f57-a999-813e540aee74
let F = centralF(2, 2)
  (; F, central=all(F * e == e * F for e in gens(parent(F))))
end

# ╔═╡ 8d941934-90e6-4fb0-94d1-873d0ed986ba
md"""
## 周期模型

`ham(T)` は局所 TL 生成元の和に負号を付けたハミルトニアンです。`transfer(A, a, b)` は `AAlg` または `UAAlg` 上で二通りの局所接続に重み `a`、`b` を付けた一行転送元です。

`momblocks(W, x)` は正の幅の affine 標準加群、または `quot(W)` で、並進と可換な `x` を厳密体上で運動量分解します。各ブロックは `k`、`eigenvalue`、入力加群の座標で基底列を並べた `basis`、作用行列 `matrix` を返します。固有値を指定するときは `primrt` に原始 `n` 乗根、`phase` に `phase^n == W.affwt^d` を満たす元を渡します。固有値は `phase * primrt^k` で、`primrt` 指定時の `phase` の既定値は 1 です。
"""

# ╔═╡ 80e83b35-ee35-4bcb-93ed-afd2832a7a46
let A = AAlg(4, 1)
  (; forward=transfer(A, 1, 0) == shift(A), backward=transfer(A, 0, 1) == shift(A, -1))
end

# ╔═╡ fc280cce-ccd7-4f23-bb6d-7b94f92a9ec5
let A = AAlg(4, 1)
  [(; b.k, b.eigenvalue, energy=b.matrix[1, 1]) for b in momblocks(Std(A, 2), ham(A))]
end

# ╔═╡ 17811817-f960-42d2-98d1-496bb2b55eee
md"""
## トーラス分配関数

`partfn(L, N)` の幅 `L` は正の偶数、高さ `N` は非負の偶数です。`resolved=true` では可縮ループと非可縮ループを別々の変数で数えます。[Böhm–Jacobsen–Jiang–Zhang, (4.2), (4.5)](https://arxiv.org/html/2202.02986v1#S4)
"""

# ╔═╡ f5d8d0ee-e054-423a-8df5-6df57664ea51
let ordinary = partfn(2, 2), resolved = partfn(2, 2; resolved=true)
  δ = gen(parent(ordinary))
  (; ordinary, resolved, agrees=evaluate(resolved, [δ, δ]) == ordinary)
end

# ╔═╡ bc192d07-bc2f-4e77-ba64-ec782afa07a3
md"""
## Klein bottle の反射付きトレース

`kbsectors(L, n)` はサイト幅 `L > 0`（ストランド `2L` 本）と `Q = n^2` に対し、ラベル `(r, s)`、加群 `W`、振幅 `mu` を持つセクターを返します。標数 2 の係数環で使える幅は `L=1` です。`matrix(W, x)` に渡す `x` は同じ幅・重みを持つ affine 代数の元で、各図が継ぎ目を横切る回数は偶数です。

`refl(2L; axis=a)` はサイト `i` を `a-i` に貼る反射のストランド置換、`refl(W; axis=a)` は基底上の反射行列です。正の偶数幅の affine 標準加群やその商にも使え、貫通線がある場合は `W.affwt^2 == 1` が必要です。`tr(W, x; axis=a)` は作用の後に反射を掛けてトレースを取ります。

幅 `L=2` の実例では、セクター `(0, 1/2)` で `e1` が重み `n` で保つ基底図を選びます。図の巻き付きが領域の印を表し、反射後に元の図へ戻った場合にその成分がトレースに加わります。
"""

# ╔═╡ 79dbaadc-1242-48e9-915d-18ecddf1dc89
@bind kbaxis html"<input type=range min=0 max=1 value=0 aria-label='反射軸 a'>"

# ╔═╡ 0a48f2fc-ff74-4be2-acf6-1251bc3d5679
let a = Int(coalesce(kbaxis, 0))
  sectors = kbsectors(2, 2)
  W = sectors[2].W
  e = gen(W.A, 1)
  bs, E, P = basis(W), matrix(W, e), refl(W; axis=a)
  j = findfirst(i -> !iszero(E[i, i]), eachindex(bs))
  k = findfirst(!iszero, P[:, j])
  traces = join((tr(v.W, e; axis=a) for v in sectors), "、")
  Markdown.MD([md"軸 **$(a)**。入力と `e1` 作用後の図（係数 $(E[j,j])）", diagram(bs[j]),
    md"反射後の図", diagram(bs[k]),
    md"この状態の対角成分は **$((P*E)[j,j])** です。セクター順の反射付きトレースは $(traces) です。"])
end

# ╔═╡ 7c6e758e-4441-4c83-9cba-2505ae022fb2
md"""
`pottsrow(W)` は `1 + eᵢ` の作用を奇数添字、偶数添字の順に合成する一行転送行列です。`kbpartfn(L, M, n; axis=0)` は高さ `M ≥ 0` の分配関数 `Z` を返します。`resolved=true` では `Z` と各セクターの `xi = tr(refl(W; axis) * pottsrow(W)^M)`、`term = mu * xi` を読めます。`Z` は `term` の総和に `n^(L*M)` を掛けた値です。
"""

# ╔═╡ 575deb61-cf33-4042-b9c0-166fe31b6468
kbpartfn(2, 2, 2; axis=Int(coalesce(kbaxis, 0)), resolved=true)

# ╔═╡ 78213f47-b421-4e1f-8dc5-23687ff4c0bd
md"""
## 組紐と Jones 多項式

`braid(n, word, A)` は `n` 本の組紐を `Alg(n, -A^2 - A^(-2))` の元にします。語の `±i` は `i` 番目と `i+1` 番目のストランドの交差で、符号が交差の向きを指定します。`jones(n, word, A)` は閉包の Jones 多項式を返し、自明な結び目を 1 に正規化します。変数は `t = A^(-4)` で、`A` を省略すると形式変数になります。
"""

# ╔═╡ 9fd71c26-f3e6-4bdc-9073-7b43855813c3
let (_, A) = laurent_polynomial_ring(QQ, :A)
  t = A^-4
  crossing = braid(2, [1], A)
  T = parent(crossing)
  trefoil = jones(2, [1, 1, 1], A)
  (; positive=crossing == A + inv(A)*gen(T, 1), cancels=braid(2, [1, -1], A) == 1, trefoil, matches=trefoil == t + t^3 - t^4)
end

# ╔═╡ Cell order:
# ╟─9ac716d0-6084-7ad1-b9bc-6f5c1e68dfdb
# ╠═ddbaa182-159b-8201-c267-e9b8cbd74d14
# ╟─b6a1376a-7c73-f242-7d67-ef6aea1294b6
# ╠═d85c7b77-0acc-9ec5-1639-80cbbb75316f
# ╠═766637a2-d55b-c834-8e14-87506b2537c6
# ╠═9b526116-3061-cdcc-a3ea-ef165e36ca53
# ╟─a2ba3da3-1c85-2828-0b6d-1cb55b9f8033
# ╠═a11d9366-7982-9542-aa4e-77f658ee2fef
# ╠═4d70d568-7dcf-c415-13e4-68f656b8bab9
# ╟─5aac7969-ce72-4b3c-b456-db66175c2a4b
# ╠═17d32ca9-63ae-4ca3-84d0-c32a63c9c063
# ╟─48221e1b-4652-c302-2268-b476fd1e0fcf
# ╠═6bf6b212-8450-2cb9-8420-b5c33d83b863
# ╠═293c0a8d-6429-5bb3-485a-9b2bbaa2297d
# ╠═811cef65-1cad-a198-2c8f-cf949a40e6b2
# ╟─804ed147-5c0a-a966-78e0-ea7ee0b60514
# ╠═f5cc4d7a-9828-b70b-1ea5-53e75359a8da
# ╟─8c7473a1-b993-6daf-466a-87a1d7dd557c
# ╠═9bf2b4e2-7914-40ef-f381-5691c0103279
# ╠═772ab47f-3749-0db5-8b56-56a236a96977
# ╟─c0521675-0c6d-40a8-abdd-7bcd11636c04
# ╠═b5887570-50eb-4271-8f5f-ec306ade57ee
# ╟─dd8f499a-2390-40d0-a39d-fcb46480a663
# ╠═5ca1208b-3d4f-4809-8b3b-4f41f5bf5e93
# ╟─a8f667c0-32fc-4b38-a3f5-0f8690982ba2
# ╠═e6d28d01-e7b3-41ac-81fd-91ff99f4e4e9
# ╠═cd2d3792-a8e3-4181-a3fe-38f78f401dc7
# ╟─cec833a0-9a0f-45ce-83ac-9ced9a98264c
# ╠═e8a3f852-f9ca-4895-bdfa-efb5e7a898df
# ╟─c945f49f-ff6f-4d45-96c9-6b9157258d45
# ╠═881bfdcb-9254-4fbc-b723-b5b7a4d2bbb6
# ╟─a147ed21-a661-47ca-a084-064a51d2cc22
# ╠═7f35dc2a-c8a3-4e0a-b91c-a378608780f2
# ╟─20bba98f-ce14-49d4-85ee-a7b46c67ed64
# ╠═76f1cc18-e86e-49f5-b059-61126d7e7514
# ╠═41ac4184-2077-4eeb-939e-b89c8b4079f6
# ╠═fb2af2e1-f31e-4adb-86e5-f31228693381
# ╟─dea96968-0488-47c0-b979-085918bdf9c7
# ╠═c9f77229-77b0-4d19-ba34-3748137ee137
# ╠═a8e1bcc8-071f-4d79-82c6-7f78ca8a450d
# ╠═6801a1ba-fbe4-4f57-a999-813e540aee74
# ╟─8d941934-90e6-4fb0-94d1-873d0ed986ba
# ╠═80e83b35-ee35-4bcb-93ed-afd2832a7a46
# ╠═fc280cce-ccd7-4f23-bb6d-7b94f92a9ec5
# ╟─17811817-f960-42d2-98d1-496bb2b55eee
# ╠═f5d8d0ee-e054-423a-8df5-6df57664ea51
# ╟─bc192d07-bc2f-4e77-ba64-ec782afa07a3
# ╠═79dbaadc-1242-48e9-915d-18ecddf1dc89
# ╠═0a48f2fc-ff74-4be2-acf6-1251bc3d5679
# ╟─7c6e758e-4441-4c83-9cba-2505ae022fb2
# ╠═575deb61-cf33-4042-b9c0-166fe31b6468
# ╟─78213f47-b421-4e1f-8dc5-23687ff4c0bd
# ╠═9fd71c26-f3e6-4bdc-9073-7b43855813c3
