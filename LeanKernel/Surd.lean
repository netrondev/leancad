/-!
# Exact numbers with square roots

In this file we define exact numbers built from square roots, and decide their signs exactly, so that no test in the
kernel has a tolerance.

First we define `Flat`, the finite sums $q_1\sqrt{n_1} + q_2\sqrt{n_2} + \dots$, where each $q_i$ is rational and each
$n_i$ is a natural number with no square factor, or none that was found. Terms that are multiples of the same root are
combined, and two sums are equal if their difference is zero. On top of these we define `Surd`, the numbers `a + b√r`
whose parts are already numbers of this kind, so that roots nest as deeply as they go.

## Main definitions

* `Flat`: a finite sum of rational multiples of square roots of natural numbers.
* `Flat.sign`: the exact sign of such a sum.
* `Surd`: a number `a + b√r` with nested roots.
* `Surd.sign`, `Surd.inv`: the exact sign and the reciprocal of such a number.
* `Surd.sqrt?`, `Surd.root?`: its square root.

## Tags

surd, square root, nested radical, exact arithmetic, sign
-/
namespace LeanKernel

/-- A sum of `q * √n` over its pairs `(n, q)`. The radicands `n` are increasing and square-free, and no `q` is
zero. -/
structure Flat where
  terms : List (Nat × Rat)
deriving DecidableEq, Repr, Inhabited

namespace Flat

def ofRat (q : Rat) : Flat := ⟨if q = 0 then [] else [(1, q)]⟩

instance : Coe Rat Flat := ⟨ofRat⟩
instance (n : Nat) : OfNat Flat n := ⟨ofRat n⟩

/-- `isqrt n` is the square root of the natural number `n`, rounded down: Lean's `Nat.sqrt`, by Newton's method. -/
def isqrt (n : Nat) : Nat := n.sqrt

/-- `put n q l` adds the term `q √n` to the sum `l`, placed in order by its radicand. -/
def put (n : Nat) (q : Rat) : List (Nat × Rat) → List (Nat × Rat)
  | [] => if q = 0 then [] else [(n, q)]
  | (m, r) :: rest =>
    if q = 0 then (m, r) :: rest
    else if n < m then (n, q) :: (m, r) :: rest
    else if n = m then (if q + r = 0 then rest else (m, q + r) :: rest)
    else (m, r) :: put n q rest

/-- Below this bound, `rootParts` finds every square factor of a number, since it tries no divisor above 20000, and no
radicand has one. Above it, a square factor may be left in. The bound only sets how much time this is given and changes
no answer: `sign`, `isZero`, `lt` and `==` are proved to agree with the real numbers whatever it is (`Surd.sign_spec`,
`isZero_spec`, `lt_spec` and `beq_spec` in `proofs/Proofs/Nested.lean`). It only decides whether two equal sums may be
written in two ways. -/
def told : Nat := 20000 * 20000 * 20000

/-- `rootParts n` is the square root of the natural number `n` written as `s √m`, with `m` square-free. It is `none`
where that would take more divisors than are tried. Once no divisor up to its cube root divides it, what is left is a
prime, a product of two primes, or the square of a prime. Where that is not reached, what is left stays unfactored, and
is replaced by its root where it is a perfect square, since signs do not need it square-free. -/
def rootParts (n : Nat) : Option (Nat × Nat) :=
  let r := isqrt n
  if r * r = n then some (r, 1)
  else
    let rec go : Nat → Nat → Nat → Nat → Nat → Option (Nat × Nat)
      | 0, _, s, k, m =>
        let r := isqrt m
        some (if r * r = m then (s * r, k) else (s, k * m))
      | fuel + 1, d, s, k, m =>
        if d * d * d > m then
          let r := isqrt m
          some (if r * r = m then (s * r, k) else (s, k * m))
        else if m % (d * d) = 0 then go fuel d (s * d) k (m / (d * d))
        else if m % d = 0 then go fuel (d + 1) s (k * d) (m / d)
        else go fuel (d + 1) s k m
    go 20000 2 1 1 n

/-- `tidy large n q` is the term `q √n`, where `n` comes from larger radicands. A square factor not found in those is
found once what is left is small enough. -/
def tidy (large : Bool) (n : Nat) (q : Rat) : Nat × Rat :=
  if large && n < told then match rootParts n with
    | some (s, m) => (m, q * s)
    | none => (n, q)
  else (n, q)

/-- The modulus $64 \cdot 63 \cdot 65 \cdot 11 \cdot 17 \cdot 19 \cdot 23 \cdot 31$. We check every radicand's residue
by it, and it fits in a word. -/
def residues : Nat := 663924381120

/-- `mayBeSquare r s` is `true` when the residue of the product of `r` and `s` modulo each of those factors can be the
residue of a square. Each mask has one bit per residue that can. -/
def mayBeSquare (r s : Nat) : Bool :=
  [(64, 0x202021202030213), (63, 0x402483012450293), (65, 0x1218a019866014613), (11, 0x23b), (17, 0x1a317), (19, 0x30af3), (23, 0x5335f), (31, 0x121d47b7)].all fun (p, squares) =>
    Nat.testBit squares ((r % p) * (s % p) % p)

/-- `ratio? n m` is the `k` with `√n = k √m`, for two roots written differently. Then `n m` is a perfect square, which
we check first by its residues. -/
def ratio? (n m : Nat) : Option Rat :=
  if n < told && m < told || m = 0 || !mayBeSquare (n % residues) (m % residues) then none
  else let r := isqrt (n * m); if r * r = n * m then some (mkRat r m) else none

/-- `insert n q l` adds the term `q √n` to the sum `l`, combined with a term of which it is a multiple, if there is
one. -/
def insert (n : Nat) (q : Rat) (l : List (Nat × Rat)) : List (Nat × Rat) :=
  match l.findSome? fun t => if n = t.1 then none else (ratio? n t.1).map (t.1, ·) with
  | some (m, k) => put m (q * k) l
  | none => put n q l

def add (a b : Flat) : Flat := ⟨a.terms.foldr (fun t acc => insert t.1 t.2 acc) b.terms⟩

def neg (a : Flat) : Flat := ⟨a.terms.map fun t => (t.1, -t.2)⟩

def scale (n : Nat) (q : Rat) (b : List (Nat × Rat)) : List (Nat × Rat) :=
  b.foldr (fun t acc =>
    let g := Nat.gcd n t.1
    let (m, p) := tidy (n ≥ told || t.1 ≥ told) (n / g * (t.1 / g)) (q * t.2 * g)
    insert m p acc) []

/-- The product of two sums, by `√m √n = g √(m/g · n/g)`, where `g` is the greatest common divisor of `m` and `n`. -/
def mul (a b : Flat) : Flat :=
  ⟨a.terms.foldr (fun t acc => (scale t.1 t.2 b.terms).foldr (fun s acc => insert s.1 s.2 acc) acc) []⟩

instance : Add Flat := ⟨add⟩
instance : Neg Flat := ⟨neg⟩
instance : Sub Flat := ⟨fun a b => a + -b⟩
instance : Mul Flat := ⟨mul⟩

/-- The value of a sum, where it is rational. -/
def rat? (a : Flat) : Option Rat :=
  match a.terms with
  | [] => some 0
  | [(1, q)] => some q
  | _ => none

/-- The number `n` with every factor `p` divided out, together with how many there were. -/
def strip (p : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, n, k => (n, k)
  | fuel + 1, n, k => if n % p = 0 then strip p fuel (n / p) (k + 1) else (n, k)

def stripped (p n : Nat) : Nat × Nat := if p ≤ 1 || n = 0 then (n, 0) else strip p n.log2 n 0

/-- `part p` splits a sum as `a + b√p`. The part `a` holds the terms with an even number of factors `p`, and the part
`b` those with an odd number, divided by `√p`. -/
def part (p : Nat) (a : Flat) : Flat × Flat :=
  let both := a.terms.foldr (fun (t : Nat × Rat) (acc : List (Nat × Rat) × List (Nat × Rat)) =>
    let nk := stripped p t.1
    let q : Rat := t.2 * ((p ^ (nk.2 / 2) : Nat) : Rat)
    let (n, q) := tidy (t.1 ≥ told) nk.1 q
    if nk.2 % 2 = 0 then (insert n q acc.1, acc.2) else (acc.1, insert n q acc.2)) ([], [])
  (Flat.mk both.1, Flat.mk both.2)

/-- `common p n` is `p`, or a smaller divisor of it where it and `n` share no more than that, or share more once `n`
is free of it. -/
def common (p n : Nat) : Nat :=
  let g := Nat.gcd p n
  if g = 1 then p else
    let h := Nat.gcd g (stripped g n).1
    if h = 1 then g else h

def commonAll (l : List (Nat × Rat)) (p : Nat) : Nat := l.foldl (fun p t => common p t.1) p

/-- `settled l fuel p` repeats `commonAll l` from `p` until it stops changing. Each time it changes, it at least
halves. -/
def settled (l : List (Nat × Rat)) : Nat → Nat → Nat
  | 0, p => p
  | fuel + 1, p => let q := commonAll l p; if q = p then p else settled l fuel q

/-- A divisor of the radicands such that each radicand, with its factors of the divisor divided out, is coprime to
it. Finding one needs no factoring. -/
def prime? (a : Flat) : Option Nat :=
  (a.terms.find? fun t => t.1 ≠ 1).map fun t => settled a.terms t.1.log2 t.1

/-- A bound that is at least the number of primes in the radicands of a sum. -/
def primes (x : Flat) : Nat := (x.terms.map fun t => t.1.log2).sum

/-- The value of a sum with every root taken as `√1`. -/
def whole (x : Flat) : Rat := (x.terms.map (·.2)).sum

def signRat (q : Rat) : Int := if q < 0 then -1 else if q = 0 then 0 else 1

/-- The sign of `a + b√p`, found from the signs of `a`, `b` and `a² - p b²`, the last of which is free of `√p`.
The `fuel` bounds the number of primes in the radicands. -/
def signIn : Nat → Flat → Int
  | 0, x => signRat x.whole
  | fuel + 1, x =>
    match prime? x with
    | none => signRat x.whole
    | some p =>
      let (a, b) := part p x
      let sa := signIn fuel a
      let sb := signIn fuel b
      if sb = 0 then sa else if sa = 0 then sb else if sa = sb then sa
      else sa * signIn fuel (a * a - ofRat p * b * b)

/-- `rootFrom n fuel r` is the square root of the natural number `n`, rounded down, by Newton's method from a value
`r` above it. Each step is closer until it lands. -/
def rootFrom (n : Nat) : Nat → Nat → Nat
  | 0, r => isqrt n + 0 * r
  | fuel + 1, r => let t := (r + n / r) / 2; if t < r then rootFrom n fuel t else r

/-- `about p n q` is `|q| √n · 2^p` rounded down twice, so it is less than two below the true value. -/
def about (p : Int) (n : Nat) (q : Rat) : Nat :=
  let top := q.num.natAbs * q.num.natAbs * n; let low := q.den * q.den
  let w := if p ≥ 0 then (top <<< (2 * p.toNat)) / low else top / (low <<< (2 * (-p).toNat))
  rootFrom w 40 (2 ^ (w.log2 / 2 + 1))

/-- `signBy bits x` is the sign of `x`, where it can be decided from each term to `bits` bits of the largest. It is
`none` where the terms come too close to cancelling for that. -/
def signBy (bits : Nat) (x : Flat) : Option Int :=
  let size := fun (t : Nat × Rat) => ((t.2.num.natAbs.log2 * 2 + t.1.log2 : Nat) : Int) - 2 * (t.2.den.log2 : Int)
  let most := x.terms.foldl (fun m t => max m (size t)) (match x.terms with | t :: _ => size t | [] => 0)
  let p := (bits : Int) - most / 2
  let sum : Int := x.terms.foldl (fun s t => let a : Int := about p t.1 t.2; if t.2.num < 0 then s - a else s + a) 0
  if sum.natAbs < 2 * x.terms.length then none else some (if sum < 0 then -1 else 1)

def sign (x : Flat) : Int :=
  match x.terms with
  | [] => 0
  | [t] => if t.2.num < 0 then -1 else if t.2.num = 0 || t.1 = 0 then 0 else 1
  | _ => ((signBy 60 x).orElse fun _ => signBy 240 x).getD (signIn x.primes x)

def isZero (a : Flat) : Bool := a.sign == 0
/-- Two sums are equal when they are the same number, however they are written. -/
instance : BEq Flat := ⟨fun a b => a.terms == b.terms || (a - b).isZero⟩

/-- The reciprocal, by `1 / (a + b√p) = (a - b√p) / (a² - p b²)`. The reciprocal of zero is zero. -/
def invIn : Nat → Flat → Flat
  | 0, x => ofRat x.whole⁻¹
  | fuel + 1, x =>
    match prime? x with
    | none => ofRat x.whole⁻¹
    | some p =>
      let (a, b) := part p x
      let norm := a * a - ofRat p * b * b
      -- The norm is zero where `√p` is an integer. Then `x` is zero, or `a = b√p` and `x = 2a`.
      if signIn fuel norm = 0 then if signIn (fuel + 1) x = 0 then ofRat 0 else invIn fuel (a + a)
      else (a - ⟨[tidy true p 1]⟩ * b) * invIn fuel norm

def inv (x : Flat) : Flat := invIn x.primes x
instance : Div Flat := ⟨fun a b => a * inv b⟩

def sqrtRat? (q : Rat) : Option Flat :=
  if q < 0 then none else if q = 0 then some ⟨[]⟩
  else do
    -- We take the roots of the numerator and the denominator separately, since they are coprime and a square factor
    -- in either is found. Then `s√m / (t√k) = s / (t k) √(m k)`.
    let (s, m) ← rootParts q.num.toNat
    let (t, k) ← rootParts q.den
    return ⟨[(m * k, mkRat s (t * k))]⟩

/-- The square root of a rational whose root is known to be findable, such as a small natural number. -/
def sqrtRat (q : Rat) : Flat := (sqrtRat? q).getD ⟨[]⟩

/-- The square root of a sum, where it is also such a sum. This covers the root of a rational, and the root of
`a + b√d` where that is the square of `√x ± √y`. -/
def sqrt? (x : Flat) : Option Flat :=
  match x.rat? with
  | some q => sqrtRat? q
  | none =>
    if sign x < 0 then none
    else match x.terms with
      | [(1, a), (d, b)] => do
        let disc := a * a - b * b * d
        if disc < 0 then none
        else
          let r ← (← sqrtRat? disc).rat?
          let s ← sqrtRat? ((a + r) / 2)
          let t ← sqrtRat? ((a - r) / 2)
          return if b < 0 then s - t else s + t
      | _ => none

def abs (x : Flat) : Flat := if sign x < 0 then -x else x

/-- A sum of a single term on its own, or in brackets. -/
def showRat (q : Rat) : String := if q.den = 1 then toString q.num else s!"{q.num}/{q.den}"

def toString (x : Flat) : String :=
  match x.terms with
  | [] => "0"
  | ts => (ts.zipIdx.map fun ((n, q), i) =>
      let a := if q < 0 then -q else q
      let sgn := if q < 0 then (if i = 0 then "-" else " - ") else (if i = 0 then "" else " + ")
      sgn ++ (if n = 1 then showRat a else if a = 1 then s!"√{n}" else s!"{showRat a}·√{n}")).foldl
        (· ++ ·) ""

instance : ToString Flat := ⟨toString⟩

end Flat

/-- An exact number, either a sum of roots of natural numbers or `a + b√r` with `r` positive. The roots are in a fixed
order, given by `before`, and `a` and `b` contain only roots that come before `√r` in it. -/
inductive Surd where
  | flat (x : Flat)
  | ext (a b r : Surd)
deriving DecidableEq, Repr

namespace Surd

instance : Inhabited Surd := ⟨.flat ⟨[]⟩⟩
def ofRat (q : Rat) : Surd := .flat (.ofRat q)
instance : Coe Rat Surd := ⟨ofRat⟩
instance (n : Nat) : OfNat Surd n := ⟨ofRat n⟩

/-- The depth to which the roots of a number are nested. -/
def depth : Surd → Nat
  | flat _ => 0
  | ext a b r => max (max a.depth b.depth) (r.depth + 1)

/-- The number of roots written in a number, nested ones included. It is at least the number of roots there are. -/
def count : Surd → Nat
  | flat _ => 0
  | ext a b r => a.count + b.count + r.count + 1

def flatOrder : List (Nat × Rat) → List (Nat × Rat) → Ordering
  | [], [] => .eq
  | [], _ => .lt
  | _, [] => .gt
  | (n, p) :: a, (m, q) :: b => (compare n m).then <| (compare p.num q.num).then <| (compare p.den q.den).then (flatOrder a b)

/-- An order on how numbers are written, which is not the order of their values. -/
def order : Surd → Surd → Ordering
  | flat x, flat y => flatOrder x.terms y.terms
  | flat _, ext .. => .lt
  | ext .., flat _ => .gt
  | ext a b r, ext c d s => (order r s).then <| (order a c).then (order b d)

/-- `before r s` is `true` when `√r` comes before `√s` in the order. The roots nested in a root come before it. -/
def before (r s : Surd) : Bool := r.depth < s.depth || r.depth == s.depth && order r s == .lt

/-- `join a b r` is `a + b√r`, or `a` alone where `b` is written as zero. -/
def join (a b r : Surd) : Surd := if b = flat ⟨[]⟩ then a else ext a b r

def addIn : Surd → Surd → Surd
  | flat x, flat y => flat (x + y)
  | flat x, ext c d s => ext (addIn (flat x) c) d s
  | ext a b r, flat y => ext (addIn a (flat y)) b r
  | ext a b r, ext c d s =>
    if r = s then join (addIn a c) (addIn b d) r
    else if before r s then ext (addIn (ext a b r) c) d s
    else ext (addIn a (ext c d s)) b r

/-- The sum of two numbers. Two numbers with no nested roots are added directly, which the proof checker can follow
too. -/
def add : Surd → Surd → Surd
  | flat x, flat y => flat (x + y)
  | x, y => addIn x y

def neg : Surd → Surd
  | flat x => flat (-x)
  | ext a b r => ext (neg a) (neg b) r

/-- The product term by term, with nothing combined. It is correct, but longer than it needs to be. -/
def mulOut : Surd → Surd → Surd
  | flat x, flat y => flat (x * y)
  | x, ext c d s => ext (mulOut x c) (mulOut x d) s
  | ext a b r, flat y => ext (mulOut a (flat y)) (mulOut b (flat y)) r

/-- The product, by `(a + b√r)(c + d√r) = ac + bd r + (ad + bc)√r`. Each step drops the last root in the order, so
there are no more steps than roots. If there were more, the product would still be correct as it is. -/
def mulIn : Nat → Surd → Surd → Surd
  | _, flat x, flat y => flat (x * y)
  | 0, x, y => mulOut x y
  | n + 1, flat x, ext c d s => join (mulIn n (flat x) c) (mulIn n (flat x) d) s
  | n + 1, ext a b r, flat y => join (mulIn n a (flat y)) (mulIn n b (flat y)) r
  | n + 1, ext a b r, ext c d s =>
    if r = s then join (add (mulIn n a c) (mulIn n (mulIn n b d) r)) (add (mulIn n a d) (mulIn n b c)) r
    else if before r s then join (mulIn n (ext a b r) c) (mulIn n (ext a b r) d) s
    else join (mulIn n a (ext c d s)) (mulIn n b (ext c d s)) r

def mul (x y : Surd) : Surd := mulIn (x.count + y.count) x y

instance : Add Surd := ⟨add⟩
instance : Neg Surd := ⟨neg⟩
instance : Sub Surd := ⟨fun a b => a + -b⟩
instance : Mul Surd := ⟨mul⟩

/-- `x.between p` is a pair of integers that bracket `x` scaled by `2^p`. -/
def between (p : Nat) : Surd → Int × Int
  | flat x => x.terms.foldl (init := ((0, 0) : Int × Int)) fun (lo, hi) (t : Nat × Rat) =>
      let a : Int := Flat.about p t.1 t.2
      if t.2.num < 0 then (lo - a - 2, hi - a) else (lo + a, hi + a + 2)
  | ext a b r =>
    let (lo, hi) := r.between p
    let root := fun (x : Int) => Flat.isqrt (x.toNat <<< p)
    let (u, v) : Int × Int := (root lo, root hi + 1)
    let (c, d) := b.between p
    let one : Int := (1 <<< p : Nat)
    let ends := [c * u, c * v, d * u, d * v]
    let (e, f) := a.between p
    (e + (ends.foldl min (c * u)).fdiv one, f - (-(ends.foldl max (c * u))).fdiv one)

/-- `signBy p x` is the sign of `x`, where `p` bits after the binary point decide it. -/
def signBy (p : Nat) (x : Surd) : Option Int :=
  let (lo, hi) := x.between p
  if lo > 0 then some 1 else if hi < 0 then some (-1) else none

/-- The sign of `a + b√r`, found from the signs of `a`, `b` and `a² - b² r`, the last of which is free of `√r`. -/
def signIn : Nat → Surd → Int
  | _, flat x => x.sign
  | 0, _ => 0
  | n + 1, ext a b r =>
    ((signBy 64 (ext a b r)).orElse fun _ => signBy 256 (ext a b r)).getD <|
      let sa := signIn n a
      let sb := signIn n b
      if sb = 0 then sa else if sa = 0 then sb else if sa = sb then sa
      else sa * signIn n (a * a - b * b * r)

def sign (x : Surd) : Int := signIn x.count x

def isZero : Surd → Bool
  | flat x => x.isZero
  | x => x.sign == 0

/-- Two numbers are equal when they are the same number, however they are written. -/
instance : BEq Surd := ⟨fun
  | flat x, flat y => x == y
  | x, y => x = y || (x - y).isZero⟩

/-- The value of a number, where it is rational and written as such. -/
def rat? : Surd → Option Rat
  | flat x => x.rat?
  | _ => none

def lt (a b : Surd) : Bool := sign (a - b) < 0
def le (a b : Surd) : Bool := sign (a - b) ≤ 0

/-- The reciprocal, by `1 / (a + b√r) = (a - b√r) / (a² - b² r)`. The reciprocal of zero is zero. -/
def invIn : Nat → Surd → Surd
  | _, flat x => flat x.inv
  | 0, _ => default
  | n + 1, ext a b r =>
    let norm := a * a - b * b * r
    -- The norm is zero where `x` is zero, or where `a = b√r` and `x = 2a`.
    if norm.isZero then if sign (ext a b r) = 0 then 0 else invIn n (a + a)
    else ext a (-b) r * invIn n norm

def inv (x : Surd) : Surd := invIn x.count x
instance : Div Surd := ⟨fun a b => a * inv b⟩

def sqrtRat? (q : Rat) : Option Surd := (Flat.sqrtRat? q).map flat
/-- The square root of a rational whose root is known to be findable, such as a small natural number. -/
def sqrtRat (q : Rat) : Surd := flat (.sqrtRat q)

def abs (x : Surd) : Surd := if sign x < 0 then -x else x

/-- A number written as `a + b√r`, with `√r` the last of its roots. It is `none` where the number is rational. -/
def last? : Surd → Option (Surd × Surd × Surd)
  | flat x => x.prime?.map fun p => let (a, b) := x.part p; (flat a, flat b, ofRat p)
  | ext a b r => some (a, b, r)

/-- The square root of a positive number, left as it stands. -/
def bare (r : Surd) : Option Surd := match r.rat? with
  | some p => sqrtRat? p
  | none => some (ext 0 1 r)

/-- The square root of a positive number, where it can be written with the roots already in the number and the root of
a rational. If `√(a + b√r) = s + t√r` then `s² + t² r = a` and `2 s t = b`, so `s²` is half of `a ± √(a² - b² r)`,
which is free of `√r`. -/
def rootIn : Nat → Surd → Option Surd
  | 0, x => x.rat?.bind sqrtRat?
  | n + 1, x => match x.rat? with
    | some q => sqrtRat? q
    | none => match x.last? with
      | none => none
      | some (a, b, r) => do
        let norm := a * a - b * b * r
        let m ← if norm.sign < 0 then none else rootIn n norm
        let half := ofRat (1 / 2)
        [(a + m) * half, (a - m) * half].findSome? fun t => if t.sign ≤ 0 then none else do
          let s ← rootIn n t
          let w ← bare r
          return (s + b * half / s * w).abs

/-- The square root of a number, where it needs no roots other than those in the number, or is a sum of roots of
natural numbers. -/
def sqrt? (x : Surd) : Option Surd :=
  match x with
  | flat y => y.sqrt?.map flat |>.orElse fun _ => if y.terms.length > 2 && x.sign > 0 then rootIn y.terms.length x else none
  | _ => match x.sign with
    | 0 => some 0
    | 1 => rootIn (x.count + 2) x
    | _ => none

/-- The largest rational that divides each number it is written with a whole number of times. -/
def content : Surd → Rat
  | flat x => x.terms.foldl (fun c t => mkRat (c.num.natAbs.gcd t.2.num.natAbs) (c.den.lcm t.2.den)) 0
  | ext a b _ => let x := a.content; let y := b.content; mkRat (x.num.natAbs.gcd y.num.natAbs) (x.den.lcm y.den)

/-- The square root of a non-negative number, kept as a new root of the number where it is not a sum of roots. -/
def root? (x : Surd) : Option Surd :=
  x.sqrt?.orElse fun _ =>
    match x.sign with
    | 0 => some 0
    | 1 => do
      let c := x.content
      return ext 0 (← sqrtRat? c) (x * ofRat c⁻¹)
    | _ => none

/-- The terms of a number, given as the rational coefficient of each product of roots. -/
def parts : Surd → List ((Nat × List Surd) × Rat)
  | flat x => x.terms.map fun (n, q) => ((n, []), q)
  | ext a b r => a.parts ++ b.parts.map fun ((n, l), q) => ((n, r :: l), q)

/-- A number as a sum of its `parts`. A part that is nothing is left out, so that a number with one part is written as
one term, which can be negated or multiplied as it stands. -/
def toString : Surd → String
  | flat x => x.toString
  | ext a b r =>
    let root := s!"({b.toString})·√({r.toString})"
    if b.parts.isEmpty then a.toString else if a.parts.isEmpty then root else s!"{a.toString} + {root}"

instance : ToString Surd := ⟨toString⟩

end Surd
end LeanKernel
