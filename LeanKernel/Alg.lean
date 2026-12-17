import LeanKernel.Surf

/-!
# Exact roots of polynomials

In this file we define `Alg`, a real root of a polynomial given exactly, and we use it to intersect a line or a
closed curve with a surface, whatever the surface's degree.

A sum of square roots cannot represent a root of a quartic, such as the intersection of a line with a torus. We
therefore store such a number by what defines it: a polynomial, and two rationals that enclose exactly one of its
roots. The number of roots between two values is computed from the signs of a sequence of remainders by
**Sturm's theorem**, and so is the sign of any other polynomial at a root, by Tarski's generalization of it. The
coefficients are the kernel's exact numbers, so nothing here has a tolerance. A line tangent to a surface has one
root there, not two or none.

## Main definitions

* `Poly`: a polynomial with exact coefficients.
* `Poly.query`: the Sturm–Tarski count of the roots of one polynomial by the sign of another.
* `Poly.roots`: every real root of a polynomial, each isolated in its own interval.
* `Alg`: a real root of a polynomial, given by the polynomial and an interval that holds no other root.
* `Num`: a parameter along a curve, either a quotient of sums of square roots or an `Alg`.
* `Surf.meetsLine`, `Surf.meetsBow`, `Surf.meetsRound`: the exact intersections of a surface with a line, a
  conic arc or cubic, and a closed curve.

## TODO

Sums and products of two such numbers, which need resultants.

## Tags

polynomial, root, Sturm sequence, real algebraic number, root isolation, intersection
-/

namespace LeanKernel

/-- A polynomial, given by its coefficients from the constant term up. The last coefficient is nonzero. -/
structure Poly where
  c : List Surd
deriving Repr, Inhabited

namespace Poly

/-- The polynomial with coefficients `l`, with the zeros after the last nonzero coefficient dropped. -/
def trim (l : List Surd) : Poly := ⟨(l.reverse.dropWhile fun x => x.sign == 0).reverse⟩

def const (x : Surd) : Poly := trim [x]
def isZero (p : Poly) : Bool := p.c.isEmpty
def degree (p : Poly) : Nat := p.c.length - 1
def lead (p : Poly) : Surd := p.c.getLast?.getD 0

/-- `both f a b` combines two coefficient lists entry by entry with `f`, padding the shorter one with zeros. -/
def both (f : Surd → Surd → Surd) : List Surd → List Surd → List Surd
  | [], b => b.map (f 0)
  | x :: a, b => f x (b.headD 0) :: both f a b.tail

def add (p q : Poly) : Poly := trim (both (fun x y => x + y) p.c q.c)
def sub (p q : Poly) : Poly := trim (both (fun x y => x - y) p.c q.c)
def neg (p : Poly) : Poly := ⟨p.c.map fun x => -x⟩
def scale (k : Surd) (p : Poly) : Poly := trim (p.c.map fun x => k * x)
/-- The single term `k xⁿ`, where `k` is nonzero. -/
def term (k : Surd) (n : Nat) : Poly := ⟨List.replicate n (0 : Surd) ++ [k]⟩
/-- The product of `p` and `q`, computed as `a₀ q + x (a₁ q + x (…))` where `a₀, a₁, …` are the
coefficients of `p`. -/
def mul (p q : Poly) : Poly :=
  p.c.foldr (fun (a : Surd) (acc : Poly) => add (scale a q) (if acc.isZero then acc else ⟨(0 : Surd) :: acc.c⟩)) (⟨[]⟩ : Poly)

def eval (p : Poly) (x : Surd) : Surd := p.c.foldr (fun (a acc : Surd) => a + x * acc) (0 : Surd)

def deriv (p : Poly) : Poly := trim ((p.c.zipIdx.drop 1).map fun (a, i) => Surd.ofRat (i : Rat) * a)

def npow (x : Surd) : Nat → Surd
  | 0 => 1
  | n + 1 => x * npow x n

/-- `divMod a b` divides `a` by a nonzero `b`. It returns the quotient and the remainder, whose degree is lower
than that of `b`. Each step removes the leading term of the remainder, so there are no more steps than `a` has
coefficients. -/
def divMod (a b : Poly) : Poly × Poly :=
  let rec go : Nat → Poly → Poly → Poly × Poly
    | 0, q, r => (q, r)
    | fuel + 1, q, r =>
      if r.c.length < b.c.length then (q, r)
      else
        let k := r.lead / b.lead
        let n := r.c.length - b.c.length
        let less := both (fun x y => x - y) r.c (List.replicate n (0 : Surd) ++ b.c.map fun x => k * x)
        go fuel (add q (term k n)) (trim (less.take (r.c.length - 1)))
  if b.isZero then ((⟨[]⟩ : Poly), a) else go a.c.length (⟨[]⟩ : Poly) a

/-- `chain a b` starts with `a` and `b`. After any two entries, the next is the remainder of the first divided by
the second, negated. The last entry is the greatest common divisor of `a` and `b`. Each entry after `b` has lower
degree than the one before, so there are at most as many entries as `b` has coefficients, plus two. -/
def chain (a b : Poly) : List Poly :=
  let rec go : Nat → Poly → Poly → List Poly
    | 0, _, _ => []
    | fuel + 1, a, b => if b.isZero then [a] else a :: go fuel b (neg (divMod a b).2)
  go (b.c.length + 2) a b

/-- The number of sign changes along a list, ignoring zeros. -/
def changes (l : List Int) : Nat :=
  ((l.filter fun s => s != 0).foldl (fun (acc : Nat × Int) s =>
    (if acc.2 != 0 && acc.2 != s then acc.1 + 1 else acc.1, s)) (0, 0)).1

def turnsAt (ch : List Poly) (x : Rat) : Nat := changes (ch.map fun p => (p.eval (Surd.ofRat x)).sign)

/-- `Poly.ivAt cs x` encloses the values on the enclosure `x` of a polynomial whose coefficients are enclosed by `cs`,
by Horner's rule, each product rounded outward to the precision `Iv.bits` (`ivAt_spec`). -/
def ivAt (cs : List Iv) (x : Iv) : Iv := cs.foldr (fun a acc => a + Iv.mul acc x Iv.bits) (Iv.ofRat 0)

/-- `p.encl` encloses each coefficient of `p`. -/
def encl (p : Poly) : List Iv := p.c.map (Iv.ofSurd ·)

/-- `p.signAt cs x` is the sign of `p` at `x`, where `cs` is `p.encl`: from the enclosure where that has one sign,
and otherwise exactly (`signAt_spec`). -/
def signAt (p : Poly) (cs : List Iv) (x : Rat) : Int :=
  match (ivAt cs (Iv.ofRat x)).signOf with
  | some s => s
  | none => (p.eval (Surd.ofRat x)).sign

/-- `lostIn ch a b` is `lost` for a chain given with the enclosures of its coefficients, which tell most signs without
exact arithmetic (`lostIn_spec`). -/
def lostIn (ch : List (Poly × List Iv)) (a b : Rat) : Int :=
  let at_ := fun (x : Rat) => Int.ofNat (changes (ch.map fun (p, cs) => p.signAt cs x))
  at_ a - at_ b

/-- `lost ch a b` is how many more sign changes the chain `ch` has at `a` than at `b`. -/
def lost (ch : List Poly) (a b : Rat) : Int := Int.ofNat (turnsAt ch a) - Int.ofNat (turnsAt ch b)

/-- `query p q a b` is the number of roots of `p` between `a` and `b` where `q` is positive, minus the number
where `q` is negative. Neither `a` nor `b` may be a root. With `q = 1` it is the number of roots, each counted
once.

By **Sturm's theorem** as generalized by Tarski, this is the number of sign changes along the chain of `p` and
`p′ q` at `a`, minus the number at `b`. -/
def query (p q : Poly) (a b : Rat) : Int := lost (chain p (mul (deriv p) q)) a b

/-- The absolute value of the resultant of the first two polynomials of the chain `ch`, computed from the
chain. It is the product, over each three consecutive entries, of the leading coefficient of the middle one
raised to the difference of the degrees of the outer two. -/
def resultant (ch : List Poly) : Surd :=
  (ch.zip ((ch.drop 1).zip (ch.drop 2 ++ [(⟨[]⟩ : Poly)]))).foldl
    (fun (acc : Surd) (t : Poly × Poly × Poly) => acc * npow t.2.1.lead.abs (t.1.degree - t.2.2.degree)) (1 : Surd)

/-- A natural number no less than `x`. -/
def above (x : Surd) : Nat := (Iv.ofSurd x).hi.ceil.toNat

/-- The sum of the absolute values of the coefficients of `p`. -/
def size (p : Poly) : Surd := p.c.foldl (fun acc a => acc + a.abs) (0 : Surd)

/-- `apart p ch` is a `d` such that no two roots of `p` are within `2^-d` of each other. The polynomial `p`
has no repeated roots, and `ch` is the chain of `p` and its derivative.

By **Mahler's bound**, two roots of a polynomial of degree `n` and discriminant `D` are further apart than
`√(3 |D|) / (n^(n/2+1) M^(n-1))`, and `M` is at most `size`. The bound only needs to be no smaller than that, so each
number in it is taken from its enclosure: the magnitudes above from their upper ends, and the resultant, whose factors
are the chain's leading coefficients, from their lower ends. Where an enclosure of one of those holds zero, the bound is
computed exactly instead. -/
def apart (p : Poly) (ch : List Poly) : Nat :=
  let n := p.degree
  let pow := fun (q : Rat) (k : Nat) => (List.replicate k q).foldl (· * ·) 1
  let high := fun (x : Surd) => let i := Iv.ofSurd x; max i.hi (-i.lo)
  let low := fun (x : Surd) => let i := Iv.ofSurd x; max (max i.lo (-i.hi)) 0
  let res := (ch.zip ((ch.drop 1).zip (ch.drop 2 ++ [(⟨[]⟩ : Poly)]))).foldl
    (fun acc (a, b, c) => acc * pow (low b.lead) (a.degree - c.degree)) (1 : Rat)
  let x : Rat :=
    if res > 0 then high p.lead * ((n ^ (n + 2) : Nat) : Rat) * pow (p.c.foldl (· + high ·) 0) (2 * n - 2) / (3 * res)
    else (above (p.lead.abs * Surd.ofRat ((n ^ (n + 2) : Nat) : Rat) * npow p.size (2 * n - 2)
      / (Surd.ofRat 3 * resultant ch)) : Rat)
  (x.ceil.toNat.log2 + 1) / 2 + 1

end Poly

/-- The simplest fraction from `lo` to `hi`, both positive, found from the first place where their continued
fractions differ. Once the steps run out it returns `lo` itself. That the result lies between `lo` and `hi` is
proved. -/
def simplest : Nat → Rat → Rat → Rat
  | 0, lo, _ => lo
  | n + 1, lo, hi =>
    let k : Rat := lo.floor
    if k = lo then lo else if k + 1 ≤ hi then k + 1 else k + 1 / simplest n (1 / (hi - k)) (1 / (lo - k))

/-- A real root of a polynomial. It is the one root of `p` between `lo` and `hi`, where `p` has no repeated
roots and neither bound is a root of it. When the two bounds are equal, it is `lo` itself. -/
structure Alg where
  p : Poly
  lo : Rat
  hi : Rat
deriving Repr, Inhabited

namespace Poly

/-- `isolate fuel p ch a b` lists the roots of `p` between `a` and `b` in increasing order, each alone in its own
interval. The polynomial `p` has no repeated roots and none at `a` or `b`. The chain `ch` of `p` and its
derivative, each with the enclosures of its coefficients, counts the roots.

We bisect the interval until it holds one root or none. A midpoint that is itself a root is returned as that
number, and divided out of `p` for the two halves. The result is `none` if `fuel` runs out, which does not
happen if `fuel` exceeds the number of bisections that bring the interval below `2^-apart`. -/
def isolate : Nat → Poly → List (Poly × List Iv) → Rat → Rat → Option (List Alg)
  | 0, _, _, _, _ => none
  | fuel + 1, p, ch, a, b =>
    let n := lostIn ch a b
    if n ≤ 0 then some []
    else if n = 1 then some [⟨p, a, b⟩]
    else
      let m := (a + b) / 2
      let hit := (p.eval (Surd.ofRat m)).sign == 0
      let rest := if hit then (divMod p ⟨[Surd.ofRat (-m), 1]⟩).1 else p
      let ch := if hit then (chain rest (deriv rest)).map (fun q => (q, q.encl)) else ch
      match isolate fuel rest ch a m, isolate fuel rest ch m b with
      | some l, some r => some (l ++ (if hit then [⟨p, m, m⟩] else []) ++ r)
      | _, _ => none

/-- How often `roots` may halve an interval for `p`, which has no repeated roots, with its chain `ch`: from the
interval that holds all its roots, by Cauchy's bound, until it is narrower than their distance apart. -/
def depth (p : Poly) (ch : List Poly) : Nat := (2 * (above (p.size / p.lead.abs) + 1)).log2 + apart p ch + 2

/-- Every real root of `p` in increasing order, each once whatever its multiplicity. It is `none` for the zero
polynomial, which vanishes everywhere. -/
def roots (p : Poly) : Option (List Alg) :=
  if p.isZero then none
  else
    -- The greatest common divisor of `p` and its derivative holds its repeated roots.
    let ch := chain p (deriv p)
    let twice := ch.getLast?.getD p
    let once := twice.degree = 0
    let p := if once then p else (divMod p twice).1
    let ch := if once then ch else chain p (deriv p)
    if p.degree = 0 then some []
    else
      -- By Cauchy's bound, no root's absolute value reaches the sum of the absolute values of the coefficients,
      -- divided by that of the leading one.
      let reach := above (p.size / p.lead.abs) + 1
      isolate (p.depth ch) p (ch.map fun q => (q, q.encl)) (-(reach : Rat)) (reach : Rat)

/-- The integral of `p` from `a` to `b`. -/
def over (p : Poly) (a b : Surd) : Surd :=
  let q : Poly := ⟨0 :: p.c.zipIdx.map fun (x, i) => x * Surd.ofRat (mkRat 1 (i + 1))⟩
  q.eval b - q.eval a

/-- `p.sqrt?` is the polynomial `q` with positive leading coefficient whose square is `p`, if there is one. From the top
down, each coefficient of `q` is what its square still lacks at that degree, divided by twice the leading
coefficient. -/
def sqrt? (p : Poly) : Option Poly := do
  let p := trim p.c
  if p.c.isEmpty then return p
  if p.degree % 2 = 1 then none
  let n := p.degree / 2
  let top ← (p.c.getD (2 * n) 0).root?
  let mut q : Array Surd := (Array.replicate (n + 1) 0).set! n top
  for k' in [0:n] do
    let k := n - 1 - k'
    let mut s : Surd := 0
    for i in [k + 1:n] do
      let j := n + k - i
      if k < j && j < n then s := s + q[i]! * q[j]!
    q := q.set! k ((p.c.getD (n + k) 0 - s) / (2 * top))
  let root := trim q.toList
  if ((root.mul root).sub p).c.isEmpty then some root else none

instance : Arith Poly where
  add := Poly.add
  sub := Poly.sub
  mul := Poly.mul
  of := Poly.const

end Poly

namespace Alg

/-- The sign of the polynomial `q` at the root `x`. -/
def sign (x : Alg) (q : Poly) : Int :=
  if x.lo = x.hi then (q.eval (Surd.ofRat x.lo)).sign else Poly.query x.p q x.lo x.hi

/-- `x.halveBy cs` is `x.halve`, where `cs` is `x.p.encl`, when enclosures tell the signs it needs, and otherwise
nothing (`halveBy_spec`). -/
def halveBy (x : Alg) (cs : List Iv) : Option Alg :=
  if x.lo = x.hi then none
  else
    let m := (x.lo + x.hi) / 2
    match (Poly.ivAt cs (Iv.ofRat m)).signOf, (Poly.ivAt cs (Iv.ofRat x.lo)).signOf with
    | some s, some s0 => some (if s = s0 then ⟨x.p, m, x.hi⟩ else ⟨x.p, x.lo, m⟩)
    | _, _ => none

/-- `x.tight` is the root `x` in an interval narrowed by halving (`Alg.halveBy`) for as long as enclosures tell the
signs that takes, and no further than the precision `Iv.bits` those enclosures carry (`tight_spec`). -/
def tight (x : Alg) : Alg :=
  let cs := x.p.encl
  (List.range Iv.bits).foldl (fun y _ => (y.halveBy cs).getD y) x

/-- `x.signFrom cs` is the sign at the root `x` of the polynomial whose coefficients `cs` encloses, where its enclosure
over the root's narrowed interval (`Alg.tight`) has one (`signFrom_spec`). -/
def signFrom (x : Alg) (cs : List Iv) : Option Int := let y := x.tight; (Poly.ivAt cs ⟨y.lo, y.hi⟩).signOf

/-- `signs q xs` is the sign of the polynomial `q` at each root in `xs`, as `xs.map (·.sign q)` (`signs_spec`). It is
taken from enclosures where they tell it (`Alg.signFrom`), and otherwise from the Sturm–Tarski chain of the root's
polynomial and `p′ q`, made once for a run of roots of one polynomial. -/
def signs (q : Poly) (xs : List Alg) : List Int :=
  let cs := q.encl
  let rec go (last : Option (List Surd × List Poly)) : List Alg → List Int
    | [] => []
    | x :: rest =>
      if x.lo = x.hi then (q.eval (Surd.ofRat x.lo)).sign :: go last rest
      else match x.signFrom cs with
        | some s => s :: go last rest
        | none =>
          let ch := match last with
            | some (c, ch) => if c = x.p.c then ch else Poly.chain x.p (Poly.mul (Poly.deriv x.p) q)
            | none => Poly.chain x.p (Poly.mul (Poly.deriv x.p) q)
          Poly.lost ch x.lo x.hi :: go (some (x.p.c, ch)) rest
  go none xs

/-- `cmpAt x c` is -1 if `x` is below `c`, 1 if it is above and 0 if they are equal. Between the two bounds of
`x` its polynomial changes sign once, at the root, so the sign at `c` decides. -/
def cmpAt (x : Alg) (c : Surd) : Int :=
  let a := Surd.ofRat x.lo
  if x.lo = x.hi then (a - c).sign
  else if (a - c).sign ≥ 0 then 1
  else if (Surd.ofRat x.hi - c).sign ≤ 0 then -1
  else
    let s := (x.p.eval c).sign
    if s = 0 then 0 else if s = (x.p.eval a).sign then 1 else -1

def cmpRat (x : Alg) (c : Rat) : Int := x.cmpAt (Surd.ofRat c)

/-- `cmp x y` is -1 if `x` is below `y`, 1 if it is above and 0 if they are equal, however each is
represented. -/
def cmp (x y : Alg) : Int :=
  if y.lo = y.hi then x.cmpRat y.lo
  else if x.lo = x.hi then -(y.cmpRat x.lo)
  else if x.cmpRat y.lo ≤ 0 then -1
  else if x.cmpRat y.hi ≥ 0 then 1
  else
    -- Now `x` lies inside the interval of `y`, where the polynomial of `y` changes sign once, at `y` itself.
    let s := x.sign y.p
    if s = 0 then 0 else if s = (y.p.eval (Surd.ofRat y.lo)).sign then -1 else 1

/-- The same root in an interval half as wide. -/
def halve (x : Alg) : Alg :=
  if x.lo = x.hi then x
  else
    let m := (x.lo + x.hi) / 2
    let s := (x.p.eval (Surd.ofRat m)).sign
    if s = 0 then ⟨x.p, m, m⟩
    else if s = (x.p.eval (Surd.ofRat x.lo)).sign then ⟨x.p, m, x.hi⟩ else ⟨x.p, x.lo, m⟩

/-- The same root in an interval at most `2^-bits` wide. We halve the interval once for each bit by which its
width exceeds that. -/
def narrow (x : Alg) (bits : Nat) : Alg :=
  let n := ((x.hi - x.lo) * (2 ^ bits : Nat)).ceil.toNat.log2 + 1
  (List.range n).foldl (fun (y : Alg) _ => y.halve) x

def within (x : Alg) (bits : Nat) : Iv := let y := x.narrow bits; ⟨y.lo, y.hi⟩

/-- A rational within `2^-bits` of the root. It is the root itself if the root is the simplest fraction between
its two bounds. -/
def rat (x : Alg) (bits : Nat) : Rat :=
  let i := x.within bits
  let r := if i.lo > 0 then simplest (2 * bits) i.lo i.hi else if i.hi < 0 then -(simplest (2 * bits) (-i.hi) (-i.lo)) else 0
  if (x.p.eval (Surd.ofRat r)).sign = 0 then r else (i.lo + i.hi) / 2

end Alg

/-- A parameter along a curve. It is either a quotient of two sums of square roots with a positive
denominator, or a root of a polynomial. -/
inductive Num where
  | quot (n d : Surd)
  | root (x : Alg)
deriving Inhabited

/-- `Num.cmp x y` is -1 if `x` is below `y`, 1 if it is above and 0 if they are equal, however each is
represented. -/
def Num.cmp : Num → Num → Int
  | quot n d, quot n' d' => (n * d' - n' * d).sign
  | root x, quot n d => x.cmpAt (n / d)
  | quot n d, root x => -(x.cmpAt (n / d))
  | root x, root y => x.cmp y

/-- The polynomial of the surface `s` along the line `p + t d`, as a polynomial in `t`. -/
def Surf.onLine (s : Surf) (p d : P3) : Poly :=
  s.poly (α := Poly) ⟨Poly.trim [p.x, d.x], Poly.trim [p.y, d.y], Poly.trim [p.z, d.z]⟩

/-- The intersections of the line `p + t d` with the surface `s`, as multiples of `d` from `p`. Every point
appears once, in order and exactly, whatever the surface's degree. The result is `none` if the line lies in the
surface. -/
def Surf.meetsLine (s : Surf) (p d : P3) : Option (List Alg) := (s.onLine p d).roots

/-- A polynomial in `t` over a power of `1 + t²`. This is what a surface's polynomial becomes around a closed
curve, with `t` the tangent of the half angle. -/
structure Turned where
  num : Poly
  k : Nat

/-- The numerator of `a` over the `k`-th power of `1 + t²`, where `k` is no less than `a.k`. -/
def Turned.lift (a : Turned) (k : Nat) : Poly :=
  (List.range (k - a.k)).foldl (fun (p : Poly) _ => Poly.mul p ⟨[1, 0, 1]⟩) a.num

instance : Arith Turned where
  add a b := let k := max a.k b.k; ⟨Poly.add (a.lift k) (b.lift k), k⟩
  sub a b := let k := max a.k b.k; ⟨Poly.sub (a.lift k) (b.lift k), k⟩
  mul a b := ⟨Poly.mul a.num b.num, a.k + b.k⟩
  of c := ⟨Poly.const c, 0⟩

/-- The polynomial of the surface `s` around `c + cos θ u + sin θ w`, in `t = tan (θ/2)`. We substitute
`cos θ = (1 - t²) / (1 + t²)` and `sin θ = 2 t / (1 + t²)` and drop the denominator, a power of `1 + t²` that is
never zero. -/
def Surf.onRound (s : Surf) (c u w : P3) : Poly :=
  let at_ := fun (c u w : Surd) => (⟨Poly.trim [c + u, w + w, c - u], 1⟩ : Turned)
  (s.poly (α := Turned) ⟨at_ c.x u.x w.x, at_ c.y u.y w.y, at_ c.z u.z w.z⟩).num

/-- A polynomial in `t` over a power of `t`. -/
structure Over where
  num : Poly
  k : Nat

def Over.lift (a : Over) (k : Nat) : Poly := if a.num.isZero then a.num else ⟨List.replicate (k - a.k) 0 ++ a.num.c⟩

instance : Arith Over where
  add a b := let k := max a.k b.k; ⟨Poly.add (a.lift k) (b.lift k), k⟩
  sub a b := let k := max a.k b.k; ⟨Poly.sub (a.lift k) (b.lift k), k⟩
  mul a b := ⟨Poly.mul a.num b.num, a.k + b.k⟩
  of c := ⟨Poly.const c, 0⟩

/-- The polynomial of the surface `s` along `c + t u + t² w`. When `back` holds, it is instead the polynomial
along `c + t u + t⁻¹ w`, times a power of `t`. -/
def Surf.onBow (s : Surf) (c u w : P3) (back : Bool) : Poly :=
  if back then
    let at_ := fun (c u w : Surd) => (⟨Poly.trim [w, c, u], 1⟩ : Over)
    (s.poly (α := Over) ⟨at_ c.x u.x w.x, at_ c.y u.y w.y, at_ c.z u.z w.z⟩).num
  else s.poly (α := Poly) ⟨Poly.trim [c.x, u.x, w.x], Poly.trim [c.y, u.y, w.y], Poly.trim [c.z, u.z, w.z]⟩

/-- The polynomial of the surface `s` along the cubic `c + t² v + (t³ + b t) w`. -/
def Surf.onCube (s : Surf) (c v w : P3) (b : Surd) : Poly :=
  let at_ := fun (c v w : Surd) => Poly.trim [c, b * w, v, w]
  s.poly (α := Poly) ⟨at_ c.x v.x w.x, at_ c.y v.y w.y, at_ c.z v.z w.z⟩

/-- The intersections of the curve of `Surf.onBow` with the surface `s`, every point once, in order and exact.
For the `t⁻¹` form, only those with `t > 0` are kept. -/
def Surf.meetsBow (s : Surf) (c u w : P3) (back : Bool) : Option (List Alg) :=
  (s.onBow c u w back).roots.map fun l => if back then l.filter fun x => x.cmpRat 0 > 0 else l

/-- The intersections of the closed curve `c + cos θ u + sin θ w` with the surface `s`, every point once and
exact. Each is given as the tangent of the half angle, which lies from -1 to 1. The angle is measured from `u`
for the half of the curve around `u` (`false`) and from `-u` for the other half (`true`), so that no point falls
where the tangent is infinite. The result is `none` if the curve lies in the surface. -/
def Surf.meetsRound (s : Surf) (c u w : P3) : Option (List (Bool × Alg)) := do
  let near ← (s.onRound c u w).roots
  let far ← (s.onRound c (-u) (-w)).roots
  return (near.filter fun x => x.cmpRat (-1) ≥ 0 && x.cmpRat 1 ≤ 0).map (fun x => (false, x))
    ++ (far.filter fun x => x.cmpRat (-1) > 0 && x.cmpRat 1 < 0).map (fun x => (true, x))

end LeanKernel
