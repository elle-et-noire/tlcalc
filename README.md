# Temperley–Lieb 代数の図式計算

`tl.jl` は、計算代数パッケージ Oscar を使って、平面および円筒上の Temperley–Lieb 代数と標準加群を図式計算する Julia モジュールです。

## Pluto ノートブック

公開 API の仕様と実行例は [intro.jl](intro.jl) にあります。リポジトリのルートで起動します。

```sh
julia --project=. -e 'using Pkg; Pkg.instantiate()'
julia --project=. -e 'using Pluto; Pluto.run(notebook="intro.jl")'
```

## テスト

```sh
julia --project=. test.jl
```
