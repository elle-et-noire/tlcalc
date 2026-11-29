# Temperley–Lieb 代数の図式計算

`tl.jl` は、計算代数パッケージ Oscar を使って、平面・affine Temperley–Lieb 代数と標準加群を図式計算する Julia モジュールです。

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
