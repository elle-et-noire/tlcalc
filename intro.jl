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

4 点の図を貼り合わせ、閉ループの重みが代数の積と標準加群にどう現れるかを調べます。
初回はリポジトリのルートで `julia --project=. -e 'using Pkg; Pkg.instantiate()'` を実行して、Oscar と Pluto を用意してください。
"""

# ╔═╡ b6a1376a-7c73-f242-7d67-ef6aea1294b6
md"""
## 図を貼り合わせる

`TL.gendgm(4, 1)` は左右それぞれの 1 番と 2 番を結ぶ生成図です。`●` が継ぎ目です。積も同じ `Dgm` 型で、`loops` と `hoops` が可縮・非可縮ループの個数です。図の上の `○ × 2` は可縮ループ2個を表します。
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
  e1, e2 = gens(T)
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

`Std(T, 2)` は貫通線が 2 本の標準加群です。`W("()||")` の `()` は弧、`|` は貫通線です。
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

`rad(W)` はグラム行列の右核の基底を返します。`δ = 0` で根基と商を比べてみます。
"""

# ╔═╡ 9bf2b4e2-7914-40ef-f381-5691c0103279
gram(W)

# ╔═╡ 772ab47f-3749-0db5-8b56-56a236a96977
let Q = quot(W)
  (; δ, dim_W=dim(W), radical=rad(W), dim_Q=dim(Q), coordinates=Q(v), action=matrix(Q, e2))
end

# ╔═╡ c0521675-0c6d-40a8-abdd-7bcd11636c04
md"`hombasis(V, W)` は、生成元の作用を保つ線形写像の基底を行列で返します。下の例では `V` の欠陥数が4、`W` の欠陥数が2です。スライダーを `δ = 0` にすると、1本の列ベクトルが現れ、その像が上で求めた根基を張ります。"

# ╔═╡ b5887570-50eb-4271-8f5f-ec306ade57ee
hombasis(Std(T, 4), W)

# ╔═╡ dd8f499a-2390-40d0-a39d-fcb46480a663
md"""
## 図を組み立てる

`TL.Dgm{m,n}` の点は左を `1:m`、右を `m+1:m+n` と上から数えます。`g ⊗ h` は `g` の下に `h` を重ねます。弧は `(始点, 終点, 巻き数)` です。円環図で下端から上端へ切れ目を越える向きが正です。
"""

# ╔═╡ 5ca1208b-3d4f-4809-8b3b-4f41f5bf5e93
let g = TL.Dgm{2,2}([(1, 2, 0), (3, 4, 0)])
  cap, cup = TL.cut(g)
  (; dgms=TL.dgms(2, 2), generator=g == TL.gendgm(2, 1), reflected=g', reassembled=cap * cup == g, stacked=g ⊗ TL.iddgm(1))
end

# ╔═╡ a8f667c0-32fc-4b38-a3f5-0f8690982ba2
md"""
## 射と代数

右辺が入力、左辺が出力です。`Hom(m, n, T)` は平面・affine の種別、係数環と `δ` を `T` から引き継ぎます。`m` 文字の括弧列に `|` が `n` 本あれば、その左側状態を射として作れます。`T(p)` は図の積 `p` の可縮ループを `δ` で評価します。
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
md"""
## 標準加群の基底と射の作用

`Std(T, d)` の幅を `N` とすると、`0 ≤ d ≤ N` かつ `N - d` は偶数です。射の左端の点数が作用の出力幅になります。
"""

# ╔═╡ e8a3f852-f9ca-4895-bdfa-efb5e7a898df
let T = Alg(4, 2), W = Std(T, 2)
  s, t = TL.half.(("()||", "|()|"))
  x = Hom(4, 2, T)("||()")'
  (; basis=basis(W), transported=T(TL.transdgm(s, t)) * W(s), projection=W(x'), matrix=matrix(W, x))
end

# ╔═╡ 20bba98f-ce14-49d4-85ee-a7b46c67ed64
md"""
## affine 版の標準加群

`W = Std(A, d; affwt)` の `W.affwt` は、貫通線が 0 本なら非可縮ループの重み（既定値 `A.loopwt`）、1 本以上なら可逆なツイスト `ρ`（既定値 `1`）です。後者のグラム形式は左にツイスト `1/ρ`、右に `ρ` の加群を取ります。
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

# ╔═╡ dea96968-0488-47c0-b979-085918bdf9c7
md"""
## トレース・射影子・中心元

`tr(x)` は図を閉じ、`tr(W, x)` は作用行列をトレースします。`jw` には漸化式 `U_0 = 1`、`U_1 = δ`、`U_{k+1} = δ U_k − U_{k-1}` の `U_1` から `U_{N-1}` までの可逆性が必要です。

中心元 `F_N` の定義は [Ridout–Saint-Aubin, Appendix A](https://archive.intlpress.com/site/pub/files/_fulltext/journals/atmp/2014/0018/0005/ATMP-2014-0018-0005-a001.pdf) を参照してください。
"""

# ╔═╡ c9f77229-77b0-4d19-ba34-3748137ee137
let A = AAlg(2, 2), U = shift(A), W = Std(A, 2)
  (; markov=tr(U), weighted=tr(U, 3), module_trace=tr(W, U))
end

# ╔═╡ a8e1bcc8-071f-4d79-82c6-7f78ca8a450d
let T = Alg(3, 2), p = jw(T)
  (; projector=p, trace=tr(p), idempotent=p^2 == p, annihilated=all(iszero(e * p) for e in gens(T)))
end

# ╔═╡ 6801a1ba-fbe4-4f57-a999-813e540aee74
let F = centralF(2, 2)
  (; F, central=all(F * e == e * F for e in gens(parent(F))))
end

# ╔═╡ 8d941934-90e6-4fb0-94d1-873d0ed986ba
md"""
## 周期模型

`shift(A, s)` は `s` サイトの並進、`ham(A)` は TL 生成元の和に負号を付けたハミルトニアンです。
運動量分解は厳密な係数体を使い、作用が並進と可換なときに計算できます。並進固有値 `phase * primrt^k` を指定するには `momblocks(W, x; primrt, phase)` を使います。
`momblocks(quot(W), x)` はグラム商加群を分解し、各ブロックの `basis` を商加群の座標で返します。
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

サイト幅 `L=2` は strand 4 本です。軸 `a` でサイト `i` を `a−i` に貼ります。
`kbsectors(L,n)` の各項はラベル `(r,s)`、加群 `W`、振幅 `mu` を持ち、`Q=n²` です。
下の図では、サイト側の領域に印を付けたセクター `(0,1/2)` で、`e1` が重み `n` で保つ基底図を選びました。
反射後に元の図へ戻ると、その重みがトレースに加わります。図の巻き付きは印の位置を表します。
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
`pottsrow(W)` は奇数番の生成元の因子を先に、偶数番を後に作用させる一行転送行列です。
`kbpartfn` は高さ `M` で各セクターの `xi = tr(P * pottsrow(W)^M)` を計算します。
下の `term` は `mu * xi`、分配関数 `Z` はその総和に `n^(L*M)` を掛けた値です。
"""

# ╔═╡ 575deb61-cf33-4042-b9c0-166fe31b6468
kbpartfn(2, 2, 2; axis=Int(coalesce(kbaxis, 0)), resolved=true)

# ╔═╡ 78213f47-b421-4e1f-8dc5-23687ff4c0bd
md"""
## 組紐と Jones 多項式

語の符号で交差の向きを指定します。Jones 多項式の変数は `t = A^(-4)` です。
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
# ╟─20bba98f-ce14-49d4-85ee-a7b46c67ed64
# ╠═76f1cc18-e86e-49f5-b059-61126d7e7514
# ╠═41ac4184-2077-4eeb-939e-b89c8b4079f6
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
