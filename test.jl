using Test
import Oscar: transpose, QQ, GF, polynomial_ring, laurent_polynomial_ring, power_series_ring, cyclotomic_field, rank, det, charpoly, evaluate

include("tl.jl")
using .TL
using .TL: dgms, gendgm, half, iddgm, cut, transdgm

ballot(n, d) = (k=(n-d)÷2; binomial(n, k) - binomial(n, k-1))
pstd(n, d) = Std(Alg(n), d)
poly(vars) = polynomial_ring(QQ, vars)
laurent(vars) = laurent_polynomial_ring(QQ, vars)
cheb(δ, k) = k < 0 ? zero(δ) : k == 0 ? one(δ) : δ*cheb(δ, k-1) - cheb(δ, k-2)

function checkblocks(f, V, x, blocks)
  K = base_ring(first(blocks).matrix)
  U, M = (matrix(K, matrix(V, y)) for y in (shift(parent(x)), x))
  B = hcat((b.basis for b in blocks)...)
  @test size(B, 2) == rank(B) == dim(V)
  @test all(f(b, K) && U*b.basis == b.eigenvalue*b.basis && M*b.basis == b.basis*b.matrix for b in blocks)
end

@testset "Temperley–Lieb algebra" begin
  @testset "Diagrams form a category" begin
    for m in 0:5, n in 0:5
      ds = dgms(m, n)
      @test length(unique(ds)) == length(ds) == (isodd(m + n) ? 0 : ballot(m + n, 0))
      @test all(iddgm(m) * g == g * iddgm(n) == g for g in ds)
    end
    for m in 0:3, n in 0:3, p in 0:3, q in 0:3, g in dgms(m, n), h in dgms(n, p), k in dgms(p, q)
      @test (g * h) * k == g * (h * k)
    end
  end

  @testset "Loops and hoops" begin
    g = gendgm(4, 1)
    p = g*g
    loops(k) = typeof(g)(g.arcs; loops=k)
    @test p == prod(cut(p)) == loops(1)
    @test p*p == loops(3)
    for δ in (0, 2)
      T = Alg(4, δ)
      @test T(p*p) == T(g)^4 && only(terms(T(p)+T(g))) == (g => δ+1)
    end

    g, h = gendgm.(2, 1:2)
    p = g*h*h
    @test p.hoops == p.loops == 1
    @test p' == h' * h' * g'
    A = AAlg(2, 2)
    @test A(p) == A(g) * A(h)^2
    @test only(terms(A(p))) == (typeof(p)(p.arcs; hoops=1) => 2)
    W = Std(A, 0; affwt=3)
    s = half(")(")
    @test W(g * g * s) == A(g)^2 * W(s) == 6 * W("()")
  end

  @testset "Closing a cup and cap" begin
    _, δ = poly(:δ)
    for T in (Alg(0, δ), AAlg(0, δ))
      H = Hom(2, 0, T)
      cap = H("()")
      @test cap' * cap == δ * one(T)
    end
  end

  @testset "Defect normal form display" begin
    T = Alg(5, 2)
    e1, e2, e3, e4 = gens(T)
    x = e2 * e1 * e3 * e4
    @test sprint(show, x; context=:tl_normal_form => :defect) == "e2*(e1*e3)*e4"
  end

  @testset "TL relations" for T in (Alg(4), AAlg(4))
    es = tlgens(T)
    for (i, e) in pairs(es), (j, f) in pairs(es)
      d = abs(i-j)
      T isa AAlg && (d = min(d, 4-d))
      @test d == 0 ? e^2 == T.loopwt*e : d == 1 ? e*f*e == e : e*f == f*e
    end
  end

  @testset "Standard modules" begin
    for n in 0:6, d in (n%2):2:n, T in (Alg(n), AAlg(n))
      W = Std(T, d)
      @test dim(W) == length(basis(W)) == (T isa Alg ? ballot(n, d) : binomial(n, (n-d)÷2))
    end
    s, t = half.(("()||", "|()|"))
    t = typeof(t)(t.arcs; loops=2)
    @test transdgm(s, t)*s == t
  end

  @testset "Functoriality and adjoints" begin
    for d in 0:4, m in d:2:4, n in d:2:4, p in d:2:4, G in basis(Hom(m, n)), H in basis(Hom(n, p))
      W = pstd(p, d)
      @test matrix(W, G*H) == matrix(pstd(n, d), G)*matrix(W, H)
    end
    for d in 0:5, m in d:2:5, n in d:2:5
      Wm, Wn = pstd(m, d), pstd(n, d)
      @test all(transpose(matrix(Wn, x))*gram(Wm) == gram(Wn)*matrix(Wm, x') for x in basis(Hom(m, n)))
    end
  end

  @testset "Tensor product and branching" begin
    for g in dgms(2, 2), g2 in dgms(2, 2), h in dgms(3, 1), h2 in dgms(1, 3)
      @test (g ⊗ h)*(g2 ⊗ h2) == (g*g2) ⊗ (h*h2)
    end
    for n in 1:6, d in (n%2):2:n, x in basis(Alg(n-1))
      @test tr(pstd(n, d), x ⊗ one(Alg(1))) == sum(tr(Std(parent(x), e), x) for e in (d-1, d+1) if 0 ≤ e < n)
    end
  end

  @testset "Ridout–Saint-Aubin central element" begin
    _, q = laurent("q")
    for n in 1:5
      F = centralF(n, q)
      T = parent(F)
      @test all(e -> F*e == e*F, gens(T))
      for d in (n%2):2:n
        @test all(v -> F * v == (q^(d + 1) + inv(q)^(d + 1)) * v, basis(Std(T, d)))
      end
    end
  end

  @testset "Affine Temperley–Lieb relations" for n in 3:4
    A = AAlg(n)
    e = tlgens(A)
    U, V = shift(A), shift(A, -1)
    @test U * V == V * U == one(A)
    @test U^n ≠ one(A)
    @test U^2 * e[n-1] == prod(e[1:(n-1)])
    @test all(U*e[i]*V == e[mod1(i+1, n)] for i in 1:n)
  end

  @testset "Algebra generators" begin
    A0 = AAlg(0, 3)
    @test gens(A0) == [gen(A0, 1)] == [A0(TL.Dgm(0, 0, (), 0, 1))]
    @test isempty(tlgens(A0)) && iszero(ham(A0)) && isone(E(A0)) && isone(F(A0))
    for n in 1:4
      for T in (AAlg(n, 3), UAAlg(n, 3; γ=2))
        es, gs = tlgens(T), gens(T)
        @test length(es) == (n == 1 ? 0 : n)
        @test gs == [es; shift(T); shift(T, -1)]
        @test gs == gen.(Ref(T), eachindex(gs))
        @test ham(T) == -sum(es; init=zero(T))
      end
      for T in (Alg(n, 3), PAlg(n, 3), UPAlg(n, 3; γ=2))
        @test gens(T) == tlgens(T) == gen.(Ref(T), eachindex(tlgens(T)))
      end
    end
  end

  @testset "Uncoiled periodic quotients" begin
    for (n, opts, k, w, size) in ((3, (; γ=2), 1, 4, 10),
                                  (4, (; α=0), 1, 1, 53),
                                  (4, (; α=3), 1, 1, 53),
                                  (4, (; γ=2), 1, 2, 17),
                                  (5, (; γ=2), 3, 4, 176),
                                  (6, (; γ=2), 2, 2, 298))
      A, T = AAlg(n, 2), UPAlg(n, 2; opts...)
      es = gens(T)
      e0 = es[end]
      cycle = prod([reverse(es[1:end-1]); e0])
      @test e0 * cycle^k == w * e0
      @test (e0 * cycle^k)' == (cycle')^k * e0'
      @test prod([e0; es[1:end-1]])^k * e0 == inv(QQ(w)) * e0
      @test length(unique(basis(T))) == dim(T) == size
      @test T(gen(A, n)) == e0
      @test_throws ArgumentError T(shift(A, 2))
      @test_throws ArgumentError T(shift(A) * gen(A, n))
      @test all(T(x*y) == T(x)*T(y) for x in tlgens(A) for y in tlgens(A))
      if haskey(opts, :α)
        @test E(T)*F(T)*E(T) == opts.α^2 * E(T)
        @test F(T)*E(T)*F(T) == opts.α^2 * F(T)
        @test !iszero(E(T)*F(T))
      elseif iseven(n)
        @test iszero(E(T)) && iszero(F(T))
      end
    end
  end

  @testset "Affine and periodic algebra families" begin
    A, P = AAlg(3, 3), PAlg(3, 3)
    U, T = UAAlg(3, 3; γ=2), UPAlg(3, 3; γ=2)
    @test isinf(dim(A)) && isinf(dim(P))
    @test dim(PAlg(0, 3)) == length(basis(PAlg(0, 3))) == 1
    @test !applicable(shift, P) && !applicable(shift, T)
    @test_throws ArgumentError P(shift(A, 2))
    @test_throws ArgumentError P(shift(A)*gen(A, 1))
    @test_throws ArgumentError P(one(T))
    @test_throws ArgumentError T(one(U))
    @test_throws ArgumentError UAAlg(3, 3)(one(T))
    e = gen(A, 3)
    wound = shift(A, -6)*e
    @test A(P(wound)) == wound && P(wound) != P(e)
    @test T(P(wound)) == 4 * T(e)
    @test U(T(P(wound))) == U(wound)
    @test tr(P(wound), 2) == tr(wound, 2)
    @test shift(U, -3) == 2 * one(U)
    @test shift(U, 3) == (1//2) * one(U)
    @test shift(U)' == shift(U', -1)
    @test all(U(x*y) == U(x)*U(y) for x in gens(A) for y in gens(A))

    for (B, expected) in ((UAAlg(1, 3; γ=2), 1), (U, 12), (UAAlg(4, 3; α=0), 72),
                           (UAAlg(4, 3; α=2), 72), (UAAlg(4, 3; γ=4), 36),
                           (UAAlg(5, 3; γ=2), 180), (UAAlg(6, 3; γ=2), 600))
      @test length(unique(basis(B))) == dim(B) == expected
    end
    U0, T0 = UAAlg(4, 3; α=0), UPAlg(4, 3; α=0)
    @test !iszero(E(T0)*F(T0)) && iszero(U0(E(T0)*F(T0))) && !iszero(E(U0))
    U2 = UAAlg(4, 3; α=2)
    @test E(U2) * shift(U2, -1) * E(U2) == 2 * E(U2)
    @test iszero(E(UAAlg(4, 3; γ=4)))
    @test transfer(U2, 1, 2) == U2(transfer(AAlg(4, 3), 1, 2))
    @test isone(matrix(U, one(U)))
    @test tr(jw(U2)) == 2
    @test_throws ArgumentError tr(one(U), 2)

    V, W = Std(T, 1), Std(T, 1; affwt=-1//2)
    @test Std(U, 1) == V && Std(P, 1; affwt=1//2) == V
    @test_throws ArgumentError Std(U, 1; affwt=-1//2)
    @test_throws ArgumentError Std(U, 3)
    @test Std(UAAlg(3, 3; γ=8), 3; affwt=1//2).affwt == 1//2
    @test isempty(hombasis(V, W))
    @test length(hombasis(T, V, W)) == length(hombasis(P, V, W)) == 1
    @test_throws ArgumentError hombasis(U, V, W)
    J = jw(U)
    @test J^2 == J && all(e -> iszero(e*J) && iszero(J*e), tlgens(U))
    @test shift(U)*J == J*shift(U) && iszero(matrix(V, J))
  end

  @testset "Affine standard modules" begin
    _, (q, n, ρ) = laurent(["q", "n", "rho"])
    A = AAlg(4, q+inv(q))
    V = Std(A, 2; affwt=ρ)
    xs = gens(A)
    e1, U = first(xs), xs[end-1]
    for d in (2, 4)
      @test all(U^4 * v == ρ^d * v for v in basis(Std(A, d; affwt=ρ)))
    end
    @test Std(A, 0).affwt == A.loopwt && isone(Std(A, 2).affwt)
    W0 = Std(A, 0; affwt=n)
    @test e1 * W0("()()") == A.loopwt * W0("()()")
    @test e1 * W0(")(()") == n * W0("()()")
    for X in (V, W0, Std(A, 4; affwt=ρ)), v in basis(X), x in xs, y in xs
      @test (x * y) * v == x * (y * v)
    end
  end

  @testset "Reflection is an anti-involution" begin
    for m in 0:3, n in 0:3, p in 0:3, g in dgms(m, n), h in dgms(n, p)
      @test g'' == g && (g * h)' == h' * g'
    end
    A = AAlg(4)
    xs = gens(A)
    @test all(e' == e for e in tlgens(A)) && shift(A)' == shift(A, -1)
    @test all((x*y)' == y'*x' for x in xs, y in xs)
  end

  @testset "Gram forms and module matrices" begin
    R, δ = poly(:δ)
    for n in 0:7, d in (n%2):2:n
      # Ridout–Saint-Aubin Gram determinant.
      factor(s) = prod(cheb(δ, j+s)^ballot(n, d+2j) for j in 1:((n-d)÷2); init=one(R))
      @test det(gram(Std(Alg(n, δ), d)))*factor(-1) == factor(d)
    end
    _, (q, n, ρ) = laurent(["q", "n", "rho"])
    A = AAlg(4, q + inv(q))
    for (d, w, v) in ((2, ρ, inv(ρ)), (4, ρ, inv(ρ)), (0, n, n))
      W, V = Std(A, d; affwt=w), Std(A, d; affwt=v)
      G = gram(W)
      @test all(transpose(matrix(V, x))*G == G*matrix(W, x') for x in gens(A))
    end
    # Graham–Lehrer degeneracy at ρ² = q^{±4}.
    @test det(gram(Std(A, 2; affwt=ρ))) == q^4 + inv(q)^4 - ρ^2 - inv(ρ)^2
  end

  @testset "Gram radicals and quotients" begin
    T = Alg(4, 0)
    W = Std(T, 2)
    s, t = W.(("()||", "||()"))
    v, Q = only(rad(W)), quot(W)
    @test dim(Q) == 2 && !iszero(v) && iszero(Q(v)) && Q(s) == Q(t)
    x = gen(T, 1)*gen(T, 2)
    @test tr(W, x) == tr(Q, x) == 1
    @test isempty(rad(pstd(4, 2)))
    @test dim(quot(Std(Alg(2, 0), 0))) == 0

    A = AAlg(4, 5//2)
    Wρ = Std(A, 2; affwt=4)
    Qρ = quot(Wρ)
    @test dim(Qρ) == 3 && iszero(Qρ(only(rad(Wρ))))
    for (V, P, xs) in ((W, Q, gens(T)), (Wρ, Qρ, gens(A)))
      @test all(P(x*v) == matrix(P, x)*P(v) for x in xs, v in basis(V))
    end
  end

  @testset "Standard module Hom bases" begin
    for (T, d) in ((Alg(4, 0), 4), (Alg(5, 1), 3))
      V, W = Std(T, d), Std(T, d-2)
      F = only(hombasis(V, W))
      @test size(F) == (dim(W), dim(V)) && rank(F) == dim(V)
      @test all(matrix(W, e)*F == F*matrix(V, e) for e in gens(T))
      d == 4 && @test iszero(quot(W).proj * F) && isempty(hombasis(W, V))
    end

    for n in 0:1
      P = pstd(n, n)
      @test isone(only(hombasis(P, P)))
      A = AAlg(n, one(GF(5)))
      V, W = Std(A, n; affwt=2), Std(A, n; affwt=3)
      @test isone(only(hombasis(V, V))) && isempty(hombasis(V, W))
    end

    A = AAlg(2, zero(GF(2)))
    W = Std(A, 0)
    Fs = hombasis(W, W)
    @test length(Fs) == 2 && rank(hcat((F[:, 1:1] for F in Fs)...)) == 2
    @test all(matrix(W, x)*F == F*matrix(W, x) for F in Fs, x in gens(A))
  end

  @testset "Markov trace and Jones–Wenzl projectors" begin
    δ = Alg(0).loopwt
    for n in 0:5
      T = Alg(n)
      P = jw(T)
      @test P^2 == P && all(e -> iszero(e * P) && iszero(P * e), gens(T))
      @test tr(P) == cheb(δ, n) && tr(one(T)) == δ^n
    end
    T = Alg(4, δ)
    for m in 0:4
      @test jw(T, m) == jw(Alg(m, δ)) ⊗ one(Alg(4-m, δ))
    end
    @test_throws ArgumentError jw(T, -1)
    @test_throws ArgumentError jw(T, 5)
    for xs in (basis(Alg(4)), gens(AAlg(4)))
      @test all(tr(x*y) == tr(y*x) for x in xs, y in xs)
    end
  end

  @testset "Uncoiled periodic Jones–Wenzl projectors" begin
    for T in (UPAlg(1), UPAlg(2, 2; γ=1), UPAlg(3), UPAlg(3, 0; γ=2),
              UPAlg(4, 3; α=0), UPAlg(4, 2; γ=2))
      P = jw(T)
      @test parent(P) == T && Dict(terms(P))[iddgm(TL.width(T))] == 1
      @test P^2 == P && all(e -> iszero(e * P) && iszero(P * e), gens(T))
    end
    T = UPAlg(2, 2; α=3)
    e, f = gens(T)
    @test jw(T) == 1 + (2//5)*(e+f) - (1//5)*(e*f+f*e)
    @test_throws ArgumentError jw(UPAlg(3, -2))
  end

  @testset "Uncoiled periodic representations and traces" begin
    for (T, d, twist) in ((UPAlg(3, 3; γ=2), 1, 1//2), (UPAlg(4, 3; α=2), 0, 2),
                          (UPAlg(4, 3; α=0), 2, 1), (UPAlg(4, 3; γ=4), 2, 1//2))
      A = AAlg(TL.width(T), T.loopwt)
      W = Std(T, d; affwt=twist)
      V = Std(A, d; affwt=twist)
      a, b = tlgens(A)[1:2]
      x, y = T(a), T(b)
      @test W == V && matrix(W, x) == matrix(V, a)
      @test matrix(W, x*y) == matrix(W, x)*matrix(W, y)
      @test matrix(T, x*y) == matrix(T, x)*matrix(T, y)
      @test isone(matrix(T, one(T)))
      P = jw(T)
      @test iszero(matrix(W, P)) && tr(W, P) == 0
      @test isone(tr(Std(T, TL.width(T)), P))
    end
    T = UPAlg(3, 3; γ=2)
    @test Std(T, 1).affwt == 1//2
    @test_throws ArgumentError Std(T, 1; affwt=1)
    @test_throws ArgumentError matrix(Std(AAlg(3, 3), 1), gen(T, 1))
    @test_throws ArgumentError Std(UPAlg(4, 3; γ=1), 0)
    @test_throws ArgumentError matrix(T, gen(UPAlg(3, 3), 1))

    for (T, w) in ((UPAlg(3, 3; γ=-1), 2), (UPAlg(4, 3; α=2), 2))
      n = TL.width(T)
      A = AAlg(n, T.loopwt)
      e = gen(A, n)
      wound = shift(A, -TL.turnstep(n)*n)*e
      @test tr(T(wound), w) == tr(wound, w) == tr(e, w)
      @test all(tr(x*y, w) == tr(y*x, w) for x in basis(T) for y in gens(T))
      @test tr(jw(T), w) == cheb(w, n) - cheb(w, n-2)
    end
    T = UPAlg(4, 3; α=2)
    @test tr(one(T)) == 16 && tr(one(T), -2) == 16
    @test_throws ArgumentError tr(one(T), 3)
    @test_throws ArgumentError tr(one(UPAlg(3, 3; γ=2)), 2)
    @test_throws ArgumentError tr(one(UPAlg(4, 3; γ=1)), 0)
    @test iszero(tr(one(UPAlg(4, 0; γ=2))))
  end

  @testset "Braids and the Jones polynomial" begin
    for n in 2:4, i in 1:(n-1)
      @test braid(n, [i, -i]) == 1
      i < n - 1 && @test braid(n, [i, i + 1, i]) == braid(n, [i + 1, i, i + 1])
      @test all(braid(n, [i, j]) == braid(n, [j, i]) for j in 1:(n-1) if abs(i - j) > 1)
    end
    _, A = laurent(:A)
    t = inv(A)^4
    for (n, w) in ((2, [1, 1, 1]), (3, [1, -2, 1, -2]), (3, [1, 1, 2, -1, 2]))
      @test jones(n, circshift(w, -1)) == jones(n, w)
      @test jones(n + 1, [w; n]) == jones(n + 1, [w; -n]) == jones(n, w)
    end
    @test jones(2, [1, 1, 1]) == t + t^3 - t^4  # trefoil
    @test jones(3, [1, -2, 1, -2]) == t^2 - t + 1 - inv(t) + inv(t)^2  # figure-eight
  end

  @testset "Torus partition function" begin
    _, δ = poly(:δ)
    # Böhm–Jacobsen–Jiang–Zhang (4.21).
    @test partfn(6, 4) == partfn(4, 6) == evalpoly(δ, (0, 786432, 2916256, 4685824, 4346912, 2603712, 1063398, 304032, 61242, 8560, 798, 48, 2))
  end

  @testset "Klein bottle sectors and reflections" begin
    @test refl(4) == [2, 1, 4, 3]
    @test refl(4; axis=1) == [4, 3, 2, 1]
    @test_throws ArgumentError refl(3)

    _, n = poly(:n)
    sectors = kbsectors(2, n)
    A = AAlg(4, n)
    e = tlgens(A)
    @test [(v.r, v.s, 2v.mu) for v in sectors] == [(0, 0, 2), (0, 1//2, 2(n^2-1)), (2, 0, n^2*(n^2-3)), (2, 1//2, (n^2-1)*(n^2-2))]
    for a in 0:1
      traces(x) = [tr(v.W, x; axis=a) for v in sectors]
      @test traces(e[1]) == [n, (1-a)*n, 0, 0]
      @test traces(e[1]*e[2]) == [1, 1, 0, 0]
      @test traces(one(A))[end] == (-1)^a
      @test sum(v.mu * t for (v, t) in zip(sectors, traces(one(A)))) == n^(4-2a)
    end
    @test tr(sectors[2].W, e[4]*e[2]) == n^2
    A = AAlg(8, 2)
    es = tlgens(A)
    for (; W) in kbsectors(4, 2), a in (-1, 0, 1)
      P = refl(W; axis=a)
      R = pottsrow(W)
      E = matrix.(Ref(W), es)
      @test isone(P^2) && P*R == R*P
      @test all(P*E[i]*P == E[mod1(2a-2-i, 8)] for i in 1:8)
      @test matrix(W, es[8]*es[1]) == E[8]*E[1]
    end
    A = AAlg(4, 2)
    V = Std(A, 2; affwt=-1)
    for W in (Std(A, 0), V, quot(V))
      P = refl(W)
      @test isone(P^2) && P*matrix(W, shift(A))*P == matrix(W, shift(A, -1))
      @test tr(W, pottsrow(W); axis=0) == tr(W, prod(i -> 1+gen(A, i), (2, 4, 1, 3)); axis=0)
    end
    # Expected values count square-lattice edge subsets, including parallel edges.
    for (L, M, z) in ((1, 3, (6480, 6480)), (2, 2, (33024, 32064)), (3, 2, (3008256, 3008256)), (4, 1, (53568, 40512))), a in 0:1
      t = kbpartfn(L, M, 2; axis=a, resolved=true)
      @test t.Z == z[a+1] == 2^(L*M)*sum(s.term for s in t.sectors)
    end
    @test kbpartfn(2, 2, 3//2; axis=1) == 4129785//1024
    @test kbpartfn(2, 0, n) == n^4
  end

  @testset "Resolved torus trace" begin
    _, (δ, n) = poly([:δ, :n])
    A = AAlg(2, δ)
    e, f = tlgens(A)
    @test tr(e, n) == tr(f, n) == δ
    @test tr(shift(A), n) == n
    @test tr(e*f, n) == n^2
    @test partfn(2, 2; resolved=true) == 2δ^2 + 8δ + 6n^2
    Z = partfn(4, 2; resolved=true)
    @test evaluate(Z, [δ, δ]) == evaluate(partfn(4, 2), δ)
    @test Z == partfn(2, 4; resolved=true)
  end

  @testset "Periodic transfer matrices" begin
    _, (q, z, w) = laurent(["q", "z", "w"])
    P, x = power_series_ring(QQ, 2, "x"; model=:capped_absolute)
    for N in 2:4
      A = AAlg(N, q + inv(q))
      t(u) = transfer(A, q * inv(u) - inv(q) * u, u - inv(u))
      Z, U, H = t(z), t(w), ham(A)
      @test Z*U == U*Z && Z*H == H*Z
      B = AAlg(N, P(3))
      @test transfer(B, 1, x) == shift(B) - x * shift(B) * ham(B)
    end
  end

  @testset "Momentum blocks" begin
    A = AAlg(4, 1)
    for (W, x, turnwt) in ((Std(A, 0), transfer(A, 1, 1), 1),
      (Std(A, 2; affwt=2), ham(A), 4))
      blocks = momblocks(W, x)
      checkblocks((b, K) -> b.eigenvalue^4 == K(turnwt), W, x, blocks)
    end

    C = AAlg(4)
    blocks = momblocks(Std(C, 2), ham(C))
    K = base_ring(first(blocks).matrix)
    R, λ = polynomial_ring(K, :λ)
    δ = only(gens(K))
    @test prod(charpoly(R, b.matrix) for b in blocks) == (λ + δ)^2 * ((λ + δ)^2 - 4)
  end

  @testset "Momentum blocks on Gram quotients" begin
    A = AAlg(4, 5//2)
    W = Std(A, 2; affwt=4)
    Q, H = quot(W), ham(A)
    _, primrt = cyclotomic_field(4)
    blocks = momblocks(Q, H; primrt, phase=2)
    checkblocks((b, _) -> b.eigenvalue == 2 * primrt^b.k, Q, H, blocks)
    P = matrix(parent(primrt), Q.proj)
    @test Dict(b.k => size(b.basis, 2) for b in blocks) ==
      Dict(b.k => 1 for b in momblocks(W, H; primrt, phase=2) if !iszero(P * b.basis))
    @test sum(b -> size(b.basis, 2), momblocks(Q, H)) == dim(Q)

    A0 = AAlg(2, 0)
    Q0 = quot(Std(A0, 0))
    @test dim(Q0) == 0 && isempty(momblocks(Q0, ham(A0)))
  end
end
