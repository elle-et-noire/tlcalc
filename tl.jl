module TL
import Base: +, -, *, ^, ==, isequal, hash, adjoint, show, one, zero, isone, iszero, parent, getproperty, checked_add, checked_mul
import Oscar: Oscar, QQ, QQFieldElem, RingElem, base_ring, basis, dim, gen, gens, matrix, tr, divexact, is_exact_type, nullspace, kronecker_product as kron
export Alg, AAlg, PAlg, UAAlg, UPAlg, Hom, Std, base_ring, basis, dim, gen, gens, tlgens, E, F, shift, draw, terms, centralF, matrix, gram, tr,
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
const PAlg{N,C} = Hom{N,N,C,true,:periodic}
const UAType1{N,C} = Hom{N,N,C,true,:ua1}
const UAType2{N,C} = Hom{N,N,C,true,:ua2}
const UAAlg{N,C} = Union{UAType1{N,C},UAType2{N,C}}
const UPType1{N,C} = Hom{N,N,C,true,:up1}
const UPType2{N,C} = Hom{N,N,C,true,:up2}
const UPAlg{N,C} = Union{UPType1{N,C},UPType2{N,C}}
const Rotating{N,C} = Union{AAlg{N,C},UAAlg{N,C}}
const Periodic = Union{PAlg,UPAlg}
const Uncoiled = Union{UAAlg,UPAlg}
const LoopQuotient = Union{UAType1,UPType1}
const TwistQuotient = Union{UAType2,UPType2}
const Restricted = Union{PAlg,Uncoiled}
const Algs = Union{Alg,AAlg,Restricted}
const Std{N,D,C,A} = Hom{N,D,C,A,true}
hom(m, n, δ, a=false, q=false, p=one(parent(δ))) = Hom{chksz(m),chksz(n),typeof(δ),a,q}(cpcoef(δ), cpcoef(p))
Hom(m, n, δ=last(Oscar.rational_function_field(QQ, :δ))) = hom(m, n, ascoef(δ))
Hom(m, n, T::Hom, a=isaff(T)) = hom(m, n, T.loopwt, a)
Alg(n, δ...) = Hom(n, n, δ...)
AAlg(n, δ...) = Hom(n, n, Alg(n, δ...), true)
PAlg(n, δ...) = hom(n, n, Alg(n, δ...).loopwt, true, :periodic)
UAAlg(n, δ...; α=nothing, γ=nothing) = uncoiled(n, δ, false, α, γ)
UPAlg(n, δ...; α=nothing, γ=nothing) = uncoiled(n, δ, true, α, γ)
function uncoiled(n, δ, periodic, α, γ)
  chk(n > 0, "width ≤ 0")
  chk(isnothing(α) || iseven(n) && isnothing(γ), "α requires even width and no γ")
  T = Alg(n, δ...)
  R = base_ring(T)
  if iseven(n) && isnothing(γ)
    return hom(n, n, T.loopwt, true, periodic ? :up1 : :ua1, R(something(α, T.loopwt)))
  end
  p = R(something(γ, 1))
  chk(Oscar.is_unit(p), "nonunit γ")
  hom(n, n, T.loopwt, true, periodic ? :up2 : :ua2, p)
end
function Std(T::Algs, d; affwt=nothing)
  n, a = width(T), isaff(T)
  chk(0 ≤ d ≤ n && iseven(n-d), "defects $d/$n")
  chk(a || isnothing(affwt), "affwt on Alg")
  p = base_ring(T)(something(affwt, stdweight(T, d)))
  chk(d == 0 || Oscar.is_unit(p), "nonunit affwt")
  W = hom(n, d, T.loopwt, a, true, p)
  chk(!(T isa Uncoiled) || descends(T, W), "standard module does not descend to this algebra") && W
end
stdweight(T, d) = d == 0 && isaff(T) ? T.loopwt : 1
function stdweight(T::Uncoiled, d)
  d == 0 && return T.affwt
  d == 1 && (T isa UAAlg || width(T) > 1) ? inv(T.affwt) : 1
end
turnstep(n) = 1 + isodd(n)
turnstep(T::Uncoiled) = T isa UPAlg ? turnstep(width(T)) : 1
hoopstep(T::Uncoiled) = T isa UPAlg ? 2 : 1
turnweight(T::LoopQuotient) = one(base_ring(T))
turnweight(T::TwistQuotient) = T.affwt
function descends(T::Algs, W::Std)
  n, d = sizes(W)
  isaff(T) == isaff(W) && width(T) == n && samewt(T, W) || return false
  T isa Uncoiled || return true
  d == n && T isa UPAlg && return true
  d == 0 && return T isa LoopQuotient && W.affwt^hoopstep(T) == T.affwt^hoopstep(T)
  # The paper's Ω is shift(n, -1), which acts by the inverse twist.
  isone((W.affwt^d * turnweight(T))^turnstep(T))
end
isaff(::Hom{M,N,C,A}) where {M,N,C,A} = A
hasrotation(T) = T isa Rotating
atwidth(W::Hom, m) = hom(m, width(W, 2), W.loopwt, isaff(W), W isa Std, W.affwt)
atwidth(T::Restricted, m) = T
sizes(::Union{Dgm{M,N},Hom{M,N}}) where {M,N} = (M, N)
width(g, side=1) = sizes(g)[side]
acting(W::Hom) = Hom(width(W), width(W), W)
base_ring(T::Hom) = parent(getfield(T, 1))
getproperty(T::Hom, k::Symbol) = cpcoef(getfield(T, k))
fields(x) = getfield.(Ref(x), 1:nfields(x))
eqkey(x) = x isa Hom ? (typeof(x), objectid(base_ring(x)), fields(x)...) : fields(x)
==(P::Hom, Q::Hom) = eqkey(P) == eqkey(Q)
samewt(A, B) = isequal(eqkey(A)[2:3], eqkey(B)[2:3])
function canact(A, B)
  B isa Restricted && return isequal(A, B)
  A isa Restricted && return B isa Std && descends(A, B)
  !(A isa Std) && isaff(A) == isaff(B) && samewt(A, B)
end
show(io::IO, W::Std) = print(io, "Std($(acting(W)), $(width(W, 2))", isaff(W) ? "; affwt=$(W.affwt)" : "", ")")
show(io::IO, T::Hom{M,N}) where {M,N} =
  print(io, isaff(T) ? "Affine " : "", M == N ? "TL_$N" : "Hom($M, $N)", "($(T.loopwt)) over ", base_ring(T))
show(io::IO, T::PAlg) = print(io, "PAlg($(width(T)), $(T.loopwt)) over ", base_ring(T))
show(io::IO, T::Uncoiled) = print(io, T isa UAAlg ? "UAAlg" : "UPAlg", "($(width(T)), $(T.loopwt); ",
  T isa LoopQuotient ? "α" : "γ", "=$(T.affwt)) over ", base_ring(T))

struct Sum{P<:Hom}; space::P; coefs::Dict; end
const Vec = Sum{<:Std}
const Endo = Sum{<:Algs}
isequal(x::Union{Hom,Sum}, y::Union{Hom,Sum}) = isequal(eqkey(x), eqkey(y))
hash(x::Union{Hom,Sum}, h::UInt) = hash(eqkey(x), h)
parent(x::Sum) = x.space
terms(x::Sum) = [g => cpcoef(c) for (g, c) in x.coefs if !iszero(c)]
isperiodic(g::Dgm{N,N}) where N = iseven(wind(g, g.hoops)) &&
  (any(t -> t[2] ≤ N, g.arcs) || g.hoops == 0 && all(t -> t[2]-t[1] == N && iszero(t[3]), g.arcs))
function uncoil(g::Dgm{N,N}, step, hoops=1) where N
  ws = (w for (a, b, w) in g.arcs if a ≤ N < b)
  if isempty(ws)
    h = g.hoops % hoops
    return Dgm(N, N, g.arcs, 0, h), g.hoops-h, false
  end
  k = step * fld(-maximum(ws), step)
  # The paper's Ω is shift(N, -1) in our boundary convention.
  Dgm(N, N, ((a, b, w+(a ≤ N < b)*k) for (a, b, w) in g.arcs)), -k, true
end
function termsum(T::Hom{M,N,C}, ts=(), cs=Dict{Dgm{M,N},C}()) where {M,N,C}
  δ, p = fields(T)
  for (g, c) in ts
    c *= δ^g.loops
    if T isa Std
      # A right cap comes last in the sorted arcs and consumes two defects.
      N > 0 && g.arcs[end][1] > M && continue
      k = g.hoops - sum(t -> (t[2]>M)*t[3], g.arcs; init=0)
      g = cychalf(g)
    elseif T isa Uncoiled
      g, k, through = uncoil(g, turnstep(T), hoopstep(T))
      !through && T isa TwistQuotient && continue
      through && T isa LoopQuotient && (k = 0)
    else
      g, k = setloops(g, 0), 0
    end
    iszero(k) || (c *= (k < 0 ? inv(p) : p)^abs(k))
    c += get(cs, g, 0)
    is_exact_type(typeof(c)) && iszero(c) ? delete!(cs, g) : (cs[g] = c)
  end
  Sum(T, cs)
end
zero(T::Hom) = termsum(T)
(T::Hom)(g, c=1) = (g=half(g); chk(sizes(g) == sizes(T), "sizes differ"); isaff(T) || chkplanar(g);
  T isa Periodic && chk(isperiodic(g), "not periodic");
  termsum(T, ((g, base_ring(T)(c)),)))
(T::Algs)(c::Scalar) = T(iddgm(width(T)), c)
one(T::Algs) = T(1)
one(x::Endo) = x.space(1)
zero(x::Sum) = zero(x.space)
iszero(x::Sum) = all(iszero, values(x.coefs))
isone(x::Sum) = x == 1
gen(T::Algs, i) = T(gendgm(width(T), i))
function gen(T::Rotating, i)
  n = width(T)
  n == 0 && i == 1 && return T(Dgm(0, 0, (), 0, 1))
  m = n > 1 ? n : 0
  n > 0 && i == m+1 && return shift(T)
  n > 0 && i == m+2 && return shift(T, -1)
  T(gendgm(n, i))
end

"""
    tlgens(T)

Return the local Temperley–Lieb generators `eᵢ` in site order.
"""
tlgens(T::Algs) = T.(gendgms(width(T), isaff(T)))
gens(T::Algs) = tlgens(T)
gens(T::Rotating) = width(T) == 0 ? [gen(T, 1)] : [tlgens(T); shift(T); shift(T, -1)]
gendgms(n, a) = gendgm.(n, 1:(n-!(a&&n>1)))
E(T::Algs) = prod(tlgens(T)[2:2:end]; init=one(T))
F(T::Algs) = prod(tlgens(T)[1:2:end]; init=one(T))
states(W::Hom) = W isa Std ? halves(sizes(W)..., isaff(W)) : dgms(sizes(W)...)
basis(T::Union{Planar,Std,Uncoiled}) = T.(states(T))
basis(T::PAlg) = (chk(width(T) ≤ 1, "infinite-dimensional PAlg"); [one(T)])
function states(T::Uncoiled; rotations=hasrotation(T))
  n = width(T)
  ds = [iddgm(n)]
  rotations && append!(ds, (shift(n, s) for s in 1:n-1))
  for d in n%2:2:(n-2)
    d == 0 && T isa TwistQuotient && continue
    append!(ds, quotientdiagrams(n, d, T isa UPAlg))
  end
  ds
end
function quotientdiagrams(n, d, periodic)
  hs = halves(n, d, true)
  step = periodic ? turnstep(n) : 1
  mids = d == 0 ? (iddgm(0),) : (shift(d, s) for s in 0:(step*d-1))
  diagrams = (u*m*v' for m in mids for u in hs for v in hs)
  d == 0 && periodic && return (Dgm(n, n, g.arcs, 0, mod(wind(g), 2)) for g in diagrams)
  (first(uncoil(g, step)) for g in diagrams if !periodic || iseven(wind(g)))
end
shift(A::Rotating, s=1) = A(shift(width(A), s))
dim(T::Union{Planar,Std}) = ((n, d)=T isa Std ? sizes(T) : (sum(sizes(T)), 0); (b, k)=(big(n), (n-d)÷2);
  iseven(n-d) * (binomial(b, k) - !isaff(T) * binomial(b, k-1)))
dim(T::Union{AAlg,PAlg}) = T isa PAlg && width(T) ≤ 1 ? 1 : Inf
function dim(T::Uncoiled)
  n = width(T)
  b = binomial(big(n-1), n÷2)^2
  T isa UAAlg && return (n+4*(T isa LoopQuotient))*b
  isodd(n) ? n*b-(n-1) : (n÷2+4*(T isa UPType1))*b-(n÷2-1)
end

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
  chk(sizes(P) == sizes(T) && (T isa Std ? canact(P, T) : P isa Union{Alg,PAlg,AAlg} && samewt(P, T)), "spaces differ");
  termsum(T, x.coefs))
function agrees(T::UAAlg, P::UPAlg)
  (T isa LoopQuotient) == (P isa LoopQuotient) || return false
  k = T isa LoopQuotient ? hoopstep(P) : turnstep(P)
  T.affwt^k == P.affwt^k
end
function (T::Restricted)(x::Endo)
  P = parent(x)
  chk(sizes(P) == sizes(T) && samewt(P, T), "spaces differ")
  chk(!(P isa Uncoiled) || isequal(P, T) || T isa UAAlg && P isa UPAlg && agrees(T, P), "parents differ")
  T isa Periodic && chk(all(isperiodic, keys(x.coefs)), "not periodic")
  termsum(T, x.coefs)
end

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
adjoint(T::Union{LoopQuotient,PAlg}) = T
adjoint(T::TwistQuotient) = (T isa UAAlg ? UAAlg : UPAlg)(width(T), T.loopwt; γ=inv(T.affwt))
adjoint(x::Sum) = (chk(!(x isa Vec), "Std adjoint"); P=x.space;
  termsum(P isa Restricted ? P' : Hom(reverse(sizes(P))..., P), (g', c) for (g, c) in x.coefs))
coords(W, cols, rows=states(W)) = matrix(base_ring(W), [get(c, s, 0) for s in rows, c in cols])
matrix(W::Std, x::Sum) = coords(atwidth(W, width(x.space)), ((x*v).coefs for v in basis(W)))
function matrix(T::Uncoiled, x::Endo)
  chk(isequal(T, parent(x)), "parents differ")
  ds = states(T)
  coords(T, ((x*T(g)).coefs for g in ds), ds)
end
gram(W::Std{N,D}) where {N,D} = reduce(vcat, matrix(W, Hom(D, N, W)(s')) for s in states(W))

chkfield(R) = R isa Hom ? chkfield(base_ring(R)) : chk(R isa Oscar.Field && is_exact_type(Oscar.elem_type(R)), "need exact field") && R
kernel(M) = eachcol(last(nullspace(M)))
hombasis(V::Std, W::Std) = hombasis(acting(V), V, W)
function hombasis(T::Algs, V::Std, W::Std)
  chk(descends(T, V) && descends(T, W), "algebra mismatch")
  R, xs = chkfield(T), [one(T); gens(T)]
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
function torusweight(g, δ, w, a=one(δ))
  # The imaginary coordinate records crossings of the closing seam.
  _, c, h = glue(g.arcs, straight(width(g), im))
  a * δ^c * w^(h+g.hoops)
end
torustrace(x, w) = sum((torusweight(g, x.space.loopwt, base_ring(x)(w), a) for (g, a) in x.coefs);
                      init=zero(base_ring(x)))
tr(x::Sum{<:Union{Alg,AAlg,PAlg}}, w=x.space.loopwt) = torustrace(x, w)
function tr(x::Sum{<:Uncoiled}, w=x.space isa LoopQuotient ? x.space.affwt : x.space.loopwt)
  T = parent(x)
  n, δ = width(T), T.loopwt
  w = base_ring(T)(w)
  # A full turn is a Dehn twist of the closure and preserves its loop weight.
  turn = turnweight(T)^turnstep(T) - 1
  hoops = T isa LoopQuotient ? w^hoopstep(T) - T.affwt^hoopstep(T) : one(w)
  for d in n%2:2:(hasrotation(T) ? n : n-2)
    relation = d == 0 ? hoops : turn
    iszero(relation) && continue
    chk(all(g -> iszero(torusweight(g, δ, w, relation)), quotientdiagrams(n, d, T isa UPAlg)),
        "homogeneous Markov trace does not descend to this algebra")
  end
  torustrace(x, w)
end
"""
    jw(T::Alg, m::Integer=width(T))

Return the Jones–Wenzl projector on the leftmost `m` strands of `T`,
with identity strands to its right. The valid range is `0 ≤ m ≤ width(T)`.
"""
function jw(T::Alg, m::Integer=width(T))
  chk(0 ≤ m ≤ width(T), "projector width must be between 0 and $(width(T))")
  P, coeff = one(T), zero(T.loopwt)
  for i in 1:(Int(m)-1)
    coeff = inv(T.loopwt - coeff)
    P -= coeff * P * gen(T, i) * P
  end
  P
end
function jw(T::Uncoiled)
  es = filter!(!iszero, tlgens(T))
  isempty(es) && return one(T)
  chkfield(T)
  ds = states(T; rotations=false)  # Identity followed by lower through-line ranks.
  bs = T.(ds)
  function block(products)
    cols = getfield.(products, :coefs)
    rows = Set(g for col in cols for g in keys(col))
    coords(T, cols, rows)
  end
  M = reduce(vcat, (block(ps) for e in es for ps in (Ref(e).*bs, bs.*Ref(e))))
  ok, c = Oscar.can_solve_with_solution(M[:, 2:end], -M[:, 1:1]; side=:right)
  chk(ok, "Jones–Wenzl projector does not exist")
  one(T) + termsum(T, zip(ds[2:end], c))
end
ham(T::Algs) = -sum(tlgens(T); init=zero(T))
transfer(A::Rotating{N}, a, b) where N = termsum(A,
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
    up, down = M == N ? ('🮨', '🮩') : ('╱', '╲')
    append!(cs, fill(fill(s > 0 ? down : up, N), abs(s)))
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
