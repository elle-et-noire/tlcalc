module TL
import Base: +, -, *, ^, ==, isequal, hash, adjoint, show, one, zero, isone, iszero, parent, getproperty, checked_add, checked_mul
import Oscar: Oscar, QQ, QQFieldElem, RingElem, base_ring, basis, dim, gen, gens, matrix, tr, divexact, is_exact_type, nullspace, kronecker_product as kron
export Alg, AAlg, Hom, Std, base_ring, basis, dim, gen, gens, E, F, shift, draw, terms, centralF, matrix, gram, tr,
  jw, ham, transfer, ⊗, braid, jones, rad, quot, hombasis, momblocks, partfn, refl, kbsectors, pottsrow, kbpartfn
const Scalar = Union{Integer,Rational,RingElem}
chk(ok, msg) = ok || throw(ArgumentError(msg))
chksz(n) = chk(0 ≤ n ≤ typemax(Int)÷3, "size $n") && Int(n)
ascoef(c, R=QQ) = c isa RingElem ? c : R(c)
cpcoef(c) = Base.deepcopy_internal(c, IdDict{Any,Any}(parent(c) => parent(c)))

struct Dgm{M,N}
  arcs::Tuple{Vararg{NTuple{3,Int}}}
  loops::Int
  hoops::Int
  Dgm(m, n, a, c=0, h=0) = new{m,n}(sort(NTuple{3,Int}.(Tuple(a))), c, h)
end
setloops(g::Dgm, c) = Dgm(sizes(g)..., g.arcs, c, g.hoops)
arc(a, b, w) = a < b ? (a, b, w) : (b, a, -w)
maparcs(f, g::Dgm) = (arc(f(a), f(b), w) for (a, b, w) in g.arcs)
isplanar(g) = g.hoops == 0 && all(iszero ∘ last, g.arcs)
chkplanar(gs...) = chk(all(isplanar, gs), "nonplanar")
caps(g::Dgm{M}, n=M, o=0) where M =
  [w == 0 ? (a-o, b-o) : (b-o, a-o+n) for (a, b, w) in g.arcs if o < a < b ≤ o+n]
thrus(g::Dgm{M}, p=0) where M = [(a, b-M+p*w) for (a, b, w) in g.arcs if a ≤ M < b]
function Dgm{M,N}(arcs; loops=0, hoops=0) where {M,N}
  m, n = chksz.((M, N))
  chk(loops ≥ 0 ≤ hoops, "loops < 0")
  chk(all(a < b && (a ≤ m < b || w in -1:0) for (a, b, w) in arcs) &&
    sort!([i for (a, b) in arcs for i in (a, b)]) == 1:(m+n), "arcs")
  g = Dgm(m, n, arcs, loops, hoops)
  chk(all(h -> caps(h) == caps(cychalf(h)), (g, g')), "crossed caps")
  t = last.(thrus(g, big(n)))
  chk(isempty(t) || hoops == 0 && issorted(t) && t[end]-t[1] < n, "defects/hoops") && g
end
straight(n, w=0, ks=1:n) = [(k, n+k, w) for k in ks]
iddgm(n) = Dgm(n, n, straight(n))
gendgm(n, i) = (chk(1 ≤ i ≤ n ≥ 2, "e$i ∉ TL_$n"); j=i%n+1;
  Dgm(n, n, [[arc(i+k, j+k, i == n) for k in (0, n)]; straight(n, 0, setdiff(1:n, (i, j)))]))
shift(n::Integer, s=1) = (chk(n > 0, "width ≤ 0"); (t, o)=fldmod(s, n);
  Dgm(n, n, [(mod1(i+o, n), n+i, -t-(i+o > n)) for i in 1:n]))
halves(n, d, a=false) =
  [cycmatch(in(c).(1:n)) for c in Oscar.combinations(1:n, (n-d)÷2) if iseven(n-d) && (a || all(c .≥ 2eachindex(c)))]
dgms(m, n) = [Dgm(m, n, maparcs(i -> i ≤ m ? i : 2m+n+1-i, s)) for s in halves(m+n, 0)]
function glue(A, B, f=identity)
  edges, counts = Dict(), [0, 0]
  for arcs in (A, B), (a, b, w) in arcs
    (u, x), (v, y) = (pop!(edges, i, (i, 0)) for i in (a, b))
    u == b && (counts[1+(w≠x)] += 1; continue)
    w += y-x
    edges[u], edges[v] = (v, w), (u, -w)
  end
  [(f(a), f(b), w) for (a, (b, w)) in edges if a < b], counts...
end
*(g::Dgm{M,N}, h::Dgm{N,P}) where {M,N,P} = ((a, c...)=glue(g.arcs, maparcs(i -> i+M, h), i -> i > M ? i-N : i);
  Dgm(M, P, a, checked_add.(fields(g)[2:3], fields(h)[2:3], c)...))
cut(g) = chkplanar(g) && (setloops(cychalf(g), g.loops), cychalf(g')')
capends(g) = findall(==(')'), hword(g))
capslides(e, s=2eachindex(e)) = [i for (a, b) in zip(s, e) for i in (b-1):-1:a]
transdgm(s::S, t::S) where S = (chkplanar(s, t); chk(s.loops ≤ t.loops, "loops decrease"); n=width(s);
  setloops(prod(i -> gendgm(n, i), [capslides(capends(t)); reverse(capslides(capends(s)) .- 1)]; init=iddgm(n)), t.loops-s.loops))
hword(g::Dgm) = (w=fill('|', width(g));
  for (a, b) in caps(g); w[a], w[mod1(b, end)] = '(', ')'; end; String(w))
cychalf(g::Dgm) = cychalf(hword(g))
cychalf(w) = cycmatch(collect(w) .== ')')
function cycmatch(c)
  n = length(c)
  chk(2sum(c) ≤ n, "excess ')'")
  st, arcs = Int[], []
  for i in circshift(1:n, 1-argmin([0; cumsum(1 .- 2c)]))
    c[i] ? (j=pop!(st); push!(arcs, arc(j, i, j > i))) : push!(st, i)
  end
  Dgm(n, length(st), [arcs; tuple.(st, n .+ eachindex(st), 0)])
end
half(g::Dgm) = g
half(w) = (g=cychalf(w); chk(hword(g) == w, "state $w") && g)
struct Hom{M,N,C,A,Q}; loopwt::C; affwt::C; end
const Planar{M,N,C} = Hom{M,N,C,false,false}
const Alg{N,C} = Planar{N,N,C}
const AAlg{N,C} = Hom{N,N,C,true,false}
const Algs = Union{Alg,AAlg}
const Std{N,D,C,A} = Hom{N,D,C,A,true}
hom(m, n, δ, a=false, q=false, p=one(parent(δ))) = Hom{chksz(m),chksz(n),typeof(δ),a,q}(cpcoef(δ), cpcoef(p))
Hom(m, n, δ=last(Oscar.rational_function_field(QQ, :δ))) = hom(m, n, ascoef(δ))
Hom(m, n, T::Hom, a=isaff(T)) = hom(m, n, T.loopwt, a)
Alg(n, δ...) = Hom(n, n, δ...)
AAlg(n, δ...) = Hom(n, n, Alg(n, δ...), true)
function Std(T::Algs, d; affwt=nothing)
  n, a = width(T), isaff(T)
  chk(0 ≤ d ≤ n && iseven(n-d), "defects $d/$n")
  chk(a || isnothing(affwt), "affwt on Alg")
  p = base_ring(T)(something(affwt, d == 0 && a ? T.loopwt : 1))
  chk(d == 0 || Oscar.is_unit(p), "nonunit affwt") && hom(n, d, T.loopwt, a, true, p)
end
isaff(::Hom{M,N,C,A}) where {M,N,C,A} = A
atwidth(W::Hom, m) = hom(m, width(W, 2), W.loopwt, isaff(W), W isa Std, W.affwt)
sizes(::Union{Dgm{M,N},Hom{M,N}}) where {M,N} = (M, N)
width(g, side=1) = sizes(g)[side]
acting(W::Hom) = Hom(width(W), width(W), W)
base_ring(T::Hom) = parent(getfield(T, 1))
getproperty(T::Hom, k::Symbol) = cpcoef(getfield(T, k))
fields(x) = getfield.(Ref(x), 1:nfields(x))
eqkey(x) = x isa Hom ? (typeof(x), objectid(base_ring(x)), fields(x)...) : fields(x)
==(P::Hom, Q::Hom) = eqkey(P) == eqkey(Q)
samewt(A, B) = isequal(eqkey(A)[2:3], eqkey(B)[2:3])
canact(A, B) = !(A isa Std) && isaff(A) == isaff(B) && samewt(A, B)
show(io::IO, W::Std) = print(io, "Std($(acting(W)), $(width(W, 2))", isaff(W) ? "; affwt=$(W.affwt)" : "", ")")
show(io::IO, T::Hom{M,N}) where {M,N} =
  print(io, isaff(T) ? "Affine " : "", M == N ? "TL_$N" : "Hom($M, $N)", "($(T.loopwt)) over ", base_ring(T))

struct Sum{P<:Hom}; space::P; coefs::Dict; end
const Vec = Sum{<:Std}
const Endo = Sum{<:Algs}
isequal(x::Union{Hom,Sum}, y::Union{Hom,Sum}) = isequal(eqkey(x), eqkey(y))
hash(x::Union{Hom,Sum}, h::UInt) = hash(eqkey(x), h)
parent(x::Sum) = x.space
terms(x::Sum) = [g => cpcoef(c) for (g, c) in x.coefs if !iszero(c)]
function termsum(T::Hom{M,N,C}, ts=(), cs=Dict{Dgm{M,N},C}()) where {M,N,C}
  δ, p = fields(T)
  for (g, c) in ts
    c *= δ^g.loops
    if T isa Std
      # A right cap comes last in the sorted arcs and consumes two defects.
      N > 0 && g.arcs[end][1] > M && continue
      k = g.hoops - sum(t -> (t[2]>M)*t[3], g.arcs; init=0)
      c *= (k < 0 ? inv(p) : p)^abs(k)
    end
    g = T isa Std ? cychalf(g) : setloops(g, 0)
    c += get(cs, g, 0)
    is_exact_type(typeof(c)) && iszero(c) ? delete!(cs, g) : (cs[g] = c)
  end
  Sum(T, cs)
end
zero(T::Hom) = termsum(T)
(T::Hom)(g, c=1) = (g=half(g); chk(sizes(g) == sizes(T), "sizes differ"); isaff(T) || chkplanar(g);
  termsum(T, ((g, base_ring(T)(c)),)))
(T::Algs)(c::Scalar) = T(iddgm(width(T)), c)
one(T::Algs) = T(1)
one(x::Endo) = x.space(1)
zero(x::Sum) = zero(x.space)
iszero(x::Sum) = all(iszero, values(x.coefs))
isone(x::Sum) = x == 1
gen(T::Algs, i) = T(gendgm(width(T), i))
gens(T::Algs) = T.(gendgms(width(T), isaff(T)))
gendgms(n, a) = gendgm.(n, 1:(n-!(a&&n>1)))
E(T::Algs) = prod(gens(T)[2:2:end]; init=one(T))
F(T::Algs) = prod(gens(T)[1:2:end]; init=one(T))
states(W::Hom) = W isa Std ? halves(sizes(W)..., isaff(W)) : dgms(sizes(W)...)
basis(T::Union{Planar,Std}) = T.(states(T))
shift(A::AAlg, s=1) = A(shift(width(A), s))
dim(T::Union{Planar,Std}) = ((n, d)=T isa Std ? sizes(T) : (sum(sizes(T)), 0); (b, k)=(big(n), (n-d)÷2);
  iseven(n-d) * (binomial(b, k) - !isaff(T) * binomial(b, k-1)))

+(x::Sum, y::Sum) = (chk(isequal(x.space, y.space), "parents differ"); termsum(x.space, y.coefs, copy(x.coefs)))
*(c::Scalar, x::Sum) = termsum(x.space, (g, base_ring(x)(c)*b) for (g, b) in x.coefs)
*(x::Sum, c::Scalar) = c * x
-(x::Sum) = -1 * x
-(x::Sum, y::Union{Sum,Scalar}) = x + -y
+(x::Endo, c::Scalar) = x + x.space(c)
+(c::Scalar, x::Endo) = x + c
-(c::Scalar, x::Endo) = c + -x
^(x::Endo, k::Integer) = prod(fill(x, k); init=one(x))
bilinear(f, T, x, y) = termsum(T, (f(g, h), a*b) for (g, a) in x.coefs for (h, b) in y.coefs)
*(x::Sum, y::Sum) = ((A, B)=(x.space, y.space);
  chk(width(A, 2) == width(B) && canact(A, B), "not composable"); bilinear(*, atwidth(B, width(A)), x, y))
==(x::Sum, y::Sum) = x.space == y.space && iszero(x - y)
isequal(::Sum, ::Scalar) = false
isequal(::Scalar, ::Sum) = false
==(x::Sum, c::Scalar) = iszero(c) ? iszero(x) : x isa Endo && (try x == x.space(c) catch; false end)
==(c::Scalar, x::Sum) = x == c
(T::Union{Std,AAlg})(x::Sum) = (P=x.space;
  chk(sizes(P) == sizes(T) && (T isa Std ? canact(P, T) : P isa Alg && samewt(P, T)), "spaces differ");
  termsum(T, x.coefs))

function shortword(g::Dgm{N,N}, a) where N
  q, es = [iddgm(N)], gendgms(N, a)
  ws = Dict(q[1] => Int[])
  for f in q, (i, e) in pairs(es)
    haskey(ws, g) && return ws[g]
    h = f*e
    h.loops > 0 || haskey(ws, h) || (push!(q, h); ws[h]=[ws[f]; i])
  end
  ws[g]
end
label(g, T=nothing) = isempty(g.arcs) ? "∅" : hword(g)
wind(g, k=0) = sum(last, g.arcs; init=k)
function label(g, T::Algs)
  bare = isempty(caps(g))
  u = bare ? -wind(g) : isodd(wind(g, g.hoops))
  es = bare ? () : shortword(u == 1 ? shift(width(g), -1)*g : g, isaff(T))
  join([[k == 1 ? x : "$x^$k" for (x, k) in (("L", bare*g.hoops), ("U", u)) if k ≠ 0]; ["e$i" for i in es]], '*')
end
sterms(x) = x isa Dgm ? ((x, 1),) : sort!(terms(x); by=fields ∘ first)
function defectlabel(g)
  w(es) = join(("e$i" for i in es), "*")
  u, l = capends(g), capends(g')
  m = reverse(accumulate((a, b) -> min(b, a-2), reverse(min.(u, l))))
  join(filter(!isempty, (w(capslides(u, m)), "($(w(m .- 1)))", w(reverse(capslides(l, m))))), '*')
end
function show(io::IO, x::Sum)
  iszero(x) && return print(io, "0")
  T = x.space
  x isa Union{Vec,Endo} || print(io, join(sizes(T), " → "), ": ")
  f = T isa Alg && get(io, :tl_normal_form, 0) == :defect ? defectlabel : g -> label(g, T)
  join(io, (x isa Endo && g == iddgm(width(T)) ? "$c" : (isone(c) ? "" : "($c)*") * f(g) for (g, c) in sterms(x)), " + ")
end
centralF(n, q) = (q=ascoef(q); T=Alg(n+2, q+inv(q)); c=Hom(n+2, n, T)("|"^n * "()");
  q^n * c' * prod(i -> 1-inv(q)*gen(T, i), [n:-1:1; 1:n]; init=one(T)) * c)
adjoint(g::Dgm{M,N}) where {M,N} = Dgm(N, M, maparcs(i -> i ≤ M ? i+N : i-M, g), g.loops, g.hoops)
adjoint(x::Sum) = (chk(!(x isa Vec), "Std adjoint"); P=x.space;
  termsum(Hom(reverse(sizes(P))..., P), (g', c) for (g, c) in x.coefs))
coords(W, cols, rows=states(W)) = matrix(base_ring(W), [get(c, s, 0) for s in rows, c in cols])
matrix(W::Std, x::Sum) = coords(atwidth(W, width(x.space)), ((x*v).coefs for v in basis(W)))
gram(W::Std{N,D}) where {N,D} = reduce(vcat, matrix(W, Hom(D, N, W)(s')) for s in states(W))

chkfield(R) = R isa Hom ? chkfield(base_ring(R)) : chk(R isa Oscar.Field && is_exact_type(Oscar.elem_type(R)), "need exact field") && R
kernel(M) = eachcol(last(nullspace(M)))
function hombasis(V::Std, W::Std)
  A = acting(V)
  chk(isequal(A, acting(W)), "algebra mismatch")
  R, xs = chkfield(V), [one(A); gens(A)]
  isaff(V) && push!(xs, width(V) == 0 ? A(Dgm(0, 0, (), 0, 1)) : shift(A))
  m, n = Int.(dim.((W, V)))
  Iw, Iv = Oscar.identity_matrix.(Ref(R), (m, n))
  # F is flattened row by row.
  M = reduce(vcat, (kron(matrix(W, x), Iv) - kron(Iw, Oscar.transpose(matrix(V, x))) for x in xs))
  [matrix(R, m, n, v) for v in kernel(M)]
end
rad(W::Std) = (chkfield(W); [termsum(W, zip(states(W), v)) for v in kernel(gram(W))])
struct Quot; W; proj; piv; end
quot(W::Std) = (chkfield(W); (r, G)=Oscar.rref(gram(W)); Quot(W, G[1:r, :], Int[findfirst(!iszero, G[i, :]) for i in 1:r]))
dim(Q::Quot) = length(Q.piv)
(Q::Quot)(v::Vec) = (chk(isequal(v.space, Q.W), "parents differ"); Q.proj * coords(Q.W, (v.coefs,)))
matrix(Q::Quot, x::Endo) = Q.proj * matrix(Q.W, x)[:, Q.piv]

function momblocks(V::Union{Std,Quot}, x::Endo; primrt=nothing, phase=nothing)
  W = V isa Quot ? V.W : V
  n, d = sizes(W)
  R = chk(isaff(W) && n > 0, "affine width > 0") && chkfield(W)
  t = W.affwt^d
  v = R isa Oscar.Generic.RationalFunctionField{QQFieldElem} ? Oscar.symbols(R) : ()
  z, p, f = if !isnothing(primrt)
    z = ascoef(primrt, R)
    z, something(phase, 1), chkfield(parent(z))
  elseif (chk(isnothing(phase), "missing primrt"); isone(t) && n ≤ 2)
    -R(-1)^n, 1, R
  elseif isone(t) && (R ≡ QQ || length(v) == 1)
    K, z = Oscar.cyclotomic_field(n)
    R ≡ QQ ? (z, 1, K) : ((S, u)=Oscar.rational_function_field(K, only(v)); (S(z), 1, c -> Oscar.evaluate(c, u)))
  else
    K = Oscar.QQBar
    chk(R ≡ QQ || R ≡ K, "supply primrt")
    Oscar.root_of_unity(K, n), Oscar.root(K(t), n), K
  end
  chk(findfirst(k -> isone(z^k), 1:n) == n, "ord(primrt) ≠ $n")
  chk(p^n == f(t), "phase^$n ≠ $t")
  U, M = (Oscar.map_entries(f, matrix(V, y)) for y in (shift(acting(W)), x))
  chk(U * M == M * U, "[U,M] ≠ 0")
  [(; k, eigenvalue=λ, basis=B, matrix=Oscar.solve(B, M*B; side=:right))
   for k in 0:(n-1) for λ in (p*z^k,) for (r, B) in (nullspace(U-λ),) if r > 0]
end
# On the torus, im records crossings of the closing seam.
tr(x::Endo, n=x.space.loopwt) = sum(x.coefs; init=zero(base_ring(x))) do (g, a)
  _, c, h = glue(g.arcs, straight(width(g), im))
  a * x.space.loopwt^c * base_ring(x)(n)^(h+g.hoops)
end
jw(T::Alg) = first(foldl(gens(T); init=(one(T), 0, 1)) do (x, a, b), e; a, b = b, T.loopwt*b-a; x-a*inv(b)*x*e*x, a, b; end)
ham(T::Algs) = -sum(gens(T); init=zero(T))
transfer(A::AAlg{N}, a, b) where N = termsum(A,
  (Dgm(N, N, [arc(i + !r[i]*N, (j = i%N+1) + r[j]*N, i == N) for i in 1:N]) =>
    base_ring(A)(a^(N-k) * b^k) for r in Iterators.product(fill((false, true), N)...) for k in (count(r),)))
partfn(L, N; resolved=false) = (chk(L > 0 ≤ N && iseven(L | N), "even L>0, even N≥0");
  (δ, n...)=gens(first(Oscar.polynomial_ring(QQ, resolved ? [:δ, :n] : :δ))); tr(transfer(AAlg(L, δ), 1, 1)^N, n...))

struct KBSector; A; r; s; end
base_ring(x::Union{Sum,Quot,KBSector}) = base_ring(getfield(x, 1))
acting(x::Union{Quot,KBSector}) = acting(getfield(x, 1))
unmarked(W) = W.r == W.s == 0
# Wound caps switch face colour at the seam. Site gaps are odd.
basis(W::KBSector) = [g for g in halves(width(W.A), 2W.r, !unmarked(W)) if W.r ≠ 0 || W.s == 0 || isodd(wind(g))]
dim(W::KBSector) = length(basis(W))
# Read the label of the first even defect, starting at site n across the seam.
anchor(W, t) = last(minimum((mod(a, width(W.A)), k) for (a, k) in t if iseven(a)))
marksign(W, src, dst) = W.r ≠ 0 ≠ W.s ? (-1)^(mod(anchor(W, dst)-anchor(W, src), 2W.r)÷2) : 1
function kbmat(f, W::KBSector, ts)
  bs = basis(W)
  key(g) = unmarked(W) ? Base.front.(g.arcs) : caps(g)
  col(g, src) = mergewith!(+, Dict(), (Dict(key(h) => c*w) for (x, c) in ts for (h, w) in (f(x, g, src),))...)
  coords(W, col.(bs, thrus.(bs)), key.(bs))
end
function matrix(W::KBSector, x::Endo)
  chk(parent(x) == W.A && all(g -> iseven(wind(g, g.hoops)), keys(x.coefs)), "Potts parent/parity")
  kbmat(W, x.coefs) do h, g, src
    p, δ = h*g, W.A.loopwt
    c = δ^p.loops
    unmarked(W) && return p, c*δ^p.hoops
    t = thrus(p)
    p.hoops == 0 && length(t) == 2W.r || return g, 0
    p, c*marksign(W, src, t)
  end
end
mirror(g::Dgm, perm) = cycmatch(collect(hword(g))[perm] .== '(')
offset(axis, n) = 2(Int(mod(axis, n÷2))-1)
refl(n::Integer; axis=0) = chk(n > 0 && iseven(n), "even N>0") && circshift(n:-1:1, offset(axis, n))
refl(W::KBSector; axis=0) = kbmat(W, (refl(width(W.A); axis) => 1,)) do perm, g, src
  # Reflection exchanges the odd and even bounding defects of a marked face.
  mirror(g, perm), marksign(W, src, ((perm[a], k+1) for (a, k) in src))
end
refl(W::Std; axis=0) = (n=pottswidth(W); chk(width(W, 2) == 0 || isone(W.affwt^2), "twist² ≠ 1");
  u=shift(acting(W), offset(axis, n)); coords(W, ((u*W(mirror(g, n:-1:1))).coefs for g in states(W))))
refl(Q::Quot; axis=0) = Q.proj * refl(Q.W; axis)[:, Q.piv]
tr(W::Union{Std,Quot,KBSector}, M; axis=nothing) = (M isa Endo && (M = matrix(W, M));
  chk(base_ring(M) ≡ base_ring(W) && allequal((size(M)..., dim(W))), "matrix size/ring");
  tr(isnothing(axis) ? M : refl(W; axis)*M))

function kbsectors(L, n)
  A = chk(L > 0, "L ≤ 0") && AAlg(2L, n)
  n = A.loopwt
  chk(L == 1 || !iszero(base_ring(A)(2)), "char 2: L≠1")
  sector(r, s, mu) = (; r, s, W=KBSector(A, r, s), mu)
  a, b, Q = one(n), n, n^2
  sectors = [sector(0, 0, a), sector(0, 1//2, Q-1)]
  for r in 2:L
    c = n*b-a
    push!(sectors, sector(r, 0, isodd(r) ? -b : divexact(n*(Q-3)*b, 2)))
    iseven(r) && push!(sectors, sector(r, 1//2, divexact((Q-1)*(c-a), 2)))
    a, b = b, c
  end
  sectors
end
pottswidth(A) = (n=width(A); chk(isaff(A) && iseven(n) && n > 0, "even affine N>0") && n)
pottsrow(W) = (A=acting(W); n=pottswidth(A); prod(i -> 1+matrix(W, gen(A, i)), [2:2:n; 1:2:n]))
function kbpartfn(L, M, n; axis=0, resolved=false)
  sectors = [(; r, s, mu, xi, term=mu*xi) for (; r, s, W, mu) in kbsectors(L, n)
             for xi in (tr(W, pottsrow(W)^chksz(M); axis),)]
  Z = ascoef(n)^checked_mul(L, M) * sum(last, sectors)
  resolved ? (; Z, sectors) : Z
end

⊗(g::Dgm{M,N}, h::Dgm{P,Q}) where {M,N,P,Q} = (chkplanar(g, h);
  Dgm(M+P, N+Q, (maparcs(i -> i+(i>M)*P, g)..., maparcs(i -> i+M+(i>P)*N, h)...), checked_add(g.loops, h.loops)))
⊗(x::Sum, y::Sum) = ((P, Q)=(x.space, y.space); chk((P, Q) isa Tuple{Planar,Planar} && samewt(P, Q), "tensor mismatch");
  bilinear(⊗, Hom((sizes(P) .+ sizes(Q))..., P), x, y))
braidvar() = last(Oscar.laurent_polynomial_ring(QQ, :A))
braid(n, w, A=braidvar()) = (B=inv(A); T=Alg(n, -A^2 - B^2);
  prod(k -> k > 0 ? A + B*gen(T, k) : B + A*gen(T, -k), w; init=one(T)))
jones(n, w, A=braidvar()) = (x=braid(n, w, A); divexact(tr(x), parent(x).loopwt) * (-A^3)^-sum(sign, w; init=0))

scol(n, rows, mark=('─')) = [i in rows ? mark : ' ' for i in 1:n]
vline!(c, i, j, s) = ((c[mod1(i, end)], c[mod1(j, end)])=s; c[mod1.((min(i, j)+1):(max(i, j)-1), end)].=('│'))
capcols(g, h, ds, corners, n, o=0) = foldl(caps(g, n, o); init=[scol(h, 1:n)]) do cs, (i, j)
  k = cld(j-i, 2)
  append!(cs, (scol(h, ds) for _ in length(cs):k))
  for c in @view cs[2:k]; c[i] = c[mod1(j, h)] = '─'; end
  vline!(cs[k+1], i, j, corners)
  cs
end
function cols(g::Dgm{M,N}, h) where {M,N}
  isplanar(g) || (h = height(g))
  t = thrus(g, N)
  pos, dst = first.(t), last.(t)
  cs = capcols(g, h, pos, "╮╯", M)
  bend!(k, to=dst[k]) = (i=pos[k]; i == to ||
    (vline!(push!(cs, scol(h, mod1.(pos, h)))[end], i, to, i < to ? "╮╰" : "╯╭"); pos[k]=to))
  if all(in(1:N), dst)
    isplanar(g) && pos == dst && push!(cs, scol(h, pos))
    foreach(bend!, [findall(pos .> dst); reverse(findall(pos .< dst))])
  elseif length(pos) == N
    s = dst[1]-pos[1]
    append!(cs, fill(fill(s > 0 ? '╲' : '╱', N), abs(s)))
  else
    lifted(i) = pos[mod1(i, end)] + fld(i-1, length(pos))*N
    while pos ≠ dst
      k = length(cs)
      foreach(i -> bend!(i, clamp(dst[i], lifted(i-1)+1, lifted(i+1)-1)), eachindex(pos))
      chk(k < length(cs), "crossed defects")
    end
  end
  append!(cs, fill(fill('│', h), g.hoops), reverse!(capcols(g, h, mod1.(dst, N), "╭╰", N, M)))
end
height(g) = max(sizes(g)..., g.hoops > 0)
show(io::IO, ::MIME"text/plain", x::Union{Dgm,Vec}) = print(io, chomp(sprint(draw, x)))
show(io::IO, g::Dgm) = print(io, g == cychalf(g) ? label(g) : "$(typeof(g))($(g.arcs); loops=$(g.loops), hoops=$(g.hoops))")
draw(x, ys...) = draw(stdout, x, ys...)
function draw(io::IO, xs...)
  ts = Iterators.product(sterms.(xs)...)
  isempty(ts) && return println(io, "0")
  for (k, t) in enumerate(ts)
    k > 1 && println(io)
    g, tail... = gs = first.(t)
    c = prod(last, t)
    (length(ts) > 1 || !isone(c)) && println(io, "($c) *")
    chk(width.(Base.front(gs), 2) == width.(tail), "boundaries differ")
    l, h = sum(g -> big(g.loops), gs), maximum(height, gs)
    l == 0 || println(io, "○ × $l")
    cs = append!(cols(g, h), ((scol(h, 1:width(b), '●'), cols(b, h)...) for b in tail)...)
    println(io, h == 0 ? "∅" : join((rstrip(lpad(i ≤ width(g) ? i : "", ndigits(h)) * ' ' *
      join(get.(cs, i, ' ')) * (i ≤ width(last(gs), 2) ? " $i" : "")) for i in 1:h), '\n'))
  end
end
end
