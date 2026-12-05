# Temperley–Lieb 代数の図式計算

`tl.jl` は、計算代数パッケージ Oscar を使って、平面および円筒上の Temperley–Lieb 代数と標準加群を図式計算する Julia モジュールです。

## Affine・periodic Temperley–Lieb 代数

| | 回転元を含む | TL 生成元で生成 |
|---|---|---|
| 巻きを保持 | `AAlg(n, δ)` | `PAlg(n, δ)` |
| 巻きを簡約 | `UAAlg(n, δ)` | `UPAlg(n, δ)` |

`shift(T, s)` は回転元を持つ型で使えます。`gens(T)` は各型の TL 生成元を返し、添字 `n` が周期境界をまたぐ生成元です。`PAlg` に affine の元を移すときは `P(x)` が各図の周期部分代数への所属を確認します。対応する `UAAlg` と `UPAlg` には、元の代数から同じ書き方で商写像を適用できます。偶数幅の `α=0` では、`UPAlg` から対応する `UAAlg` への写像で非可縮ループが 1 個ある図がゼロになります。 [論文 §2–3](https://arxiv.org/html/2302.12782#S2)

## Uncoiled Temperley–Lieb 代数

```julia
include("tl.jl")
using .TL

T = UPAlg(4, 2; α=3)
E(T) * F(T) * E(T) == 9 * E(T)
dim(T)  # 53
```

- 奇数幅では `UPAlg(n, δ; γ=1)` で貫通線の巻きを 2 周ごとに `γ^2` で評価します。
- 偶数幅では `UPAlg(n, δ; α=δ)` で巻きを 1 周ごとに除き、非可縮ループ 2 個を `α^2` で評価します。
- 偶数幅で `γ` を指定すると、巻きを 1 周ごとに `γ` で評価し、貫通線のない図をゼロにします。

対応する `UAAlg` では奇数幅の巻きを 1 周ごとに `γ` で評価し、偶数幅の `α` 型では非可縮ループを 1 個ごとに `α` で評価します。巻きの正方向は論文の Ω（`shift(n, -1)`）に合わせています。`γ` には係数環の可逆元を指定します。

`basis(T)` は商の図式基底を返します。周期部分代数に属する affine の元 `x` は `T(x)` で商に移せます。商の定義は [Langlois-Rémillard と Morin-Duchesne の論文 §3.1](https://arxiv.org/html/2302.12782#S3.SS1) に従います。

`jw(UPAlg(4, 3; α=2))` は Jones–Wenzl 射影子を返します。`jw(UAAlg(4, 3; α=2))` は全回転セクターを合わせた射影子を返します。係数の計算には厳密体上の線形方程式を使い、解がない場合は `ArgumentError` になります。

```julia
T = UPAlg(4, 3; α=2)
x = ham(T)
matrix(T, x)              # 図式基底での左正則表現
W = Std(T, 2; affwt=1)
matrix(W, x)              # 貫通線 2 本の標準加群での作用
tr(W, x)                  # 作用行列のトレース
tr(jw(T))                 # 同次 Markov トレース。結果は 2
```

`Std(T, d; affwt=ρ)` は、商の関係を満たす affine 標準加群を返します。中間の貫通線数では奇数幅で `(ρ^d * γ)^2 == 1`、偶数幅で `ρ^d == 1`（`α` 型）または `ρ^d * γ == 1`（`γ` 型）が必要です。既定の `ρ` は 1 で、奇数幅の中間 `d=1` では `inv(γ)` です。`d=0` は `α` 型にあり、既定のループ重みは `α` です。 [論文 §3.2](https://arxiv.org/html/2302.12782#S3.SS2)

`UAAlg` では `ρ^d == 1`（`α` 型）または `ρ^d * γ == 1`（`γ` 型）が `d=n` でも必要です。`hombasis(T, V, W)` は `T` の生成元に対する加群準同型を求め、回転元は `AAlg` と `UAAlg` で条件に加えます。`hombasis(V, W)` は加群の元の平面・affine 作用から計算します。

`tr(x, w)` はトーラス上の非可縮ループを一律に `w` で評価し、その評価が商の関係を満たさないときは `ArgumentError` になります。既定の `w` は `α` 型で `α`、それ以外では `δ` です。 [論文 §6.3](https://arxiv.org/html/2302.12782#S6.SS3)

## Pluto ノートブック

[イントロダクション](intro.jl) では、図の合成や標準加群から、周期模型と Jones 多項式までを実行しながら読めます。リポジトリのルートで起動します。

```sh
julia --project=. -e 'using Pkg; Pkg.instantiate()'
julia --project=. -e 'using Pluto; Pluto.run(notebook="intro.jl")'
```

## テスト

```sh
julia --project=. test.jl
```
