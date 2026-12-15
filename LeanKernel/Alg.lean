/-
Roots of polynomials, exactly.

A sum of square roots cannot say a root of a quartic, such as where a line passes a torus. Such a number
is kept here as what defines it: a polynomial, and two rationals with that one root of it between them.
How many roots lie between two numbers is told by the signs of a row of remainders (Sturm), and so is
the sign of any other polynomial at a root (Tarski). The polynomials' numbers are the kernel's exact
ones, so nothing here has a tolerance: a line that touches a surface has one root there, not two or none.

Where a line or a closed curve meets a surface is told so, whatever the surface's degree. Such a place is put in
order with any other on its curve, and a rational found between two (`Num`).

Not here yet: sums and products of two such numbers, which want resultants.
-/
import LeanKernel.Surf
namespace LeanKernel

/-- A polynomial by its numbers from the constant up, the last of them not zero. -/
structure Poly where
  c : List Surd
deriving Repr, Inhabited

namespace Poly

/-- Without the zeros after its last number that is not one. -/
def trim (l : List Surd) : Poly := ⟨(l.reverse.dropWhile fun x => x.sign == 0).reverse⟩

def const (x : Surd) : Poly := trim [x]
def isZero (p : Poly) : Bool := p.c.isEmpty
def degree (p : Poly) : Nat := p.c.length - 1
def lead (p : Poly) : Surd := p.c.getLast?.getD 0

/-- Two rows number by number, the shorter going on in zeros. -/
def both (f : Surd → Surd → Surd) : List Surd → List Surd → List Surd
  | [], b => b.map (f 0)
  | x :: a, b => f x (b.headD 0) :: both f a b.tail

def add (p q : Poly) : Poly := trim (both (fun x y => x + y) p.c q.c)
def sub (p q : Poly) : Poly := trim (both (fun x y => x - y) p.c q.c)
def neg (p : Poly) : Poly := ⟨p.c.map fun x => -x⟩
def scale (k : Surd) (p : Poly) : Poly := trim (p.c.map fun x => k * x)
/-- `k xⁿ` and nothing more, `k` not zero. -/
def term (k : Surd) (n : Nat) : Poly := ⟨List.replicate n (0 : Surd) ++ [k]⟩
/-- `a₀ q + x (a₁ q + x (…))`. -/
def mul (p q : Poly) : Poly :=
  p.c.foldr (fun (a : Surd) (acc : Poly) => add (scale a q) (if acc.isZero then acc else ⟨(0 : Surd) :: acc.c⟩)) (⟨[]⟩ : Poly)

def eval (p : Poly) (x : Surd) : Surd := p.c.foldr (fun (a acc : Surd) => a + x * acc) (0 : Surd)

def deriv (p : Poly) : Poly := trim ((p.c.zipIdx.drop 1).map fun (a, i) => Surd.ofRat (i : Rat) * a)

/-- `p (x - c)`: its roots are `c` more. -/
def shift (p : Poly) (c : Rat) : Poly :=
  p.c.foldr (fun (a : Surd) (acc : Poly) => add (const a) (mul ⟨[Surd.ofRat (-c), 1]⟩ acc)) (⟨[]⟩ : Poly)

/-- What holds every value it has over an enclosure. -/
def over (p : Poly) (x : Iv) : Iv := p.c.foldr (fun (a : Surd) (acc : Iv) => Iv.ofSurd a + x * acc) (Iv.ofRat 0)

def npow (x : Surd) : Nat → Surd
  | 0 => 1
  | n + 1 => x * npow x n

/-- How many times `b`, which is not nothing, goes into `a`, and what is left: of lower degree than `b`.
Each step takes the highest power off what is left, so there are no more steps than `a` has numbers. -/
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

/-- `a`, `b`, and after any two the next: what the first leaves over the second, its sign turned. The last
is what divides both. Each after `b` is of lower degree than the one before, so there are no more than `b`
has numbers, and two. -/
def chain (a b : Poly) : List Poly :=
  let rec go : Nat → Poly → Poly → List Poly
    | 0, _, _ => []
    | fuel + 1, a, b => if b.isZero then [a] else a :: go fuel b (neg (divMod a b).2)
  go (b.c.length + 2) a b

/-- How many times the sign turns along a row, zeros left out. -/
def changes (l : List Int) : Nat :=
  ((l.filter fun s => s != 0).foldl (fun (acc : Nat × Int) s =>
    (if acc.2 != 0 && acc.2 != s then acc.1 + 1 else acc.1, s)) (0, 0)).1

def turnsAt (ch : List Poly) (x : Rat) : Nat := changes (ch.map fun p => (p.eval (Surd.ofRat x)).sign)

/-- Over the roots of `p` between `a` and `b`, neither of them a root: at how many `q` is above zero, less
at how many it is below. With `q = 1` that is how many roots there are, each counted once. (Sturm's
theorem as Tarski widened it: the turns of sign along the chain of `p` and `p′ q`, at `a` less at `b`.) -/
def query (p q : Poly) (a b : Rat) : Int :=
  let ch := chain p (mul (deriv p) q)
  Int.ofNat (turnsAt ch a) - Int.ofNat (turnsAt ch b)

/-- The absolute value of the resultant of the two a chain begins with, from the chain: over each three in
a row, the middle one's first number to the power of the degrees between the outer two. -/
def resultant (ch : List Poly) : Surd :=
  (ch.zip ((ch.drop 1).zip (ch.drop 2 ++ [(⟨[]⟩ : Poly)]))).foldl
    (fun (acc : Surd) (t : Poly × Poly × Poly) => acc * npow t.2.1.lead.abs (t.1.degree - t.2.2.degree)) (1 : Surd)

/-- A whole number no less than this one. -/
def above (x : Surd) : Nat := (Iv.ofSurd x).hi.ceil.toNat

/-- The sum of its numbers' sizes. -/
def size (p : Poly) : Surd := p.c.foldl (fun acc a => acc + a.abs) (0 : Surd)

/-- `d` such that no two roots of `p`, which has none twice, are within `2^-d` of each other. By Mahler's
bound: two roots of a polynomial of degree `n` and discriminant `D` are further apart than
`√(3 |D|) / (n^(n/2+1) M^(n-1))`, and `M` is no more than `size`. -/
def apart (p : Poly) : Nat :=
  let n := p.degree
  let x := p.lead.abs * Surd.ofRat ((n ^ (n + 2) : Nat) : Rat) * npow p.size (2 * n - 2)
    / (Surd.ofRat 3 * resultant (chain p (deriv p)))
  ((above x).log2 + 1) / 2 + 1

end Poly

/-- A real root of a polynomial: the one root `p` has between `lo` and `hi`, where `p` has no root twice
and neither of the two is a root of it; or `lo` itself, where the two are one number. -/
structure Alg where
  p : Poly
  lo : Rat
  hi : Rat
deriving Repr, Inhabited

namespace Poly

/-- The roots between `a` and `b` of `p`, which has no root twice and none at `a` or `b`: in rising order,
each alone between its two numbers. The span is halved until one root or none is in it; a half's end that
is itself a root is given as that number, and divided out of `p` for the halves. None where `fuel` runs
out, which it does not if it is more than the halvings that bring the span below `2^-apart`. -/
def isolate : Nat → Poly → Rat → Rat → Option (List Alg)
  | 0, _, _, _ => none
  | fuel + 1, p, a, b =>
    let n := query p (const (1 : Surd)) a b
    if n ≤ 0 then some []
    else if n = 1 then some [⟨p, a, b⟩]
    else
      let m := (a + b) / 2
      let hit := (p.eval (Surd.ofRat m)).sign == 0
      let rest := if hit then (divMod p ⟨[Surd.ofRat (-m), 1]⟩).1 else p
      match isolate fuel rest a m, isolate fuel rest m b with
      | some l, some r => some (l ++ (if hit then [⟨p, m, m⟩] else []) ++ r)
      | _, _ => none

/-- With each of its roots once: what divides it and its slope is its roots that are more than once. -/
def squarefree (p : Poly) : Poly :=
  let twice := (chain p (deriv p)).getLast?.getD p
  if twice.degree = 0 then p else (divMod p twice).1

/-- Every real root, each once however many times it is one, in rising order. None of the polynomial
that is nothing, which is zero everywhere. -/
def roots (p : Poly) : Option (List Alg) :=
  if p.isZero then none
  else
    let p := p.squarefree
    if p.degree = 0 then some []
    else
      -- (Cauchy: no root is as far from zero as the sum of the sizes over the first number's.)
      let reach := above (p.size / p.lead.abs) + 1
      isolate ((2 * reach).log2 + apart p + 2) p (-(reach : Rat)) (reach : Rat)

instance : Arith Poly where
  add := Poly.add
  sub := Poly.sub
  mul := Poly.mul
  of := Poly.const

end Poly

namespace Alg

/-- The sign of a polynomial at it: by what the polynomial comes to over the two numbers it is between, where
that is clear of zero, and else by the row of remainders. -/
def sign (x : Alg) (q : Poly) : Int :=
  if x.lo = x.hi then (q.eval (Surd.ofRat x.lo)).sign else
    let v := q.over ⟨x.lo, x.hi⟩
    if v.lo > 0 then 1 else if v.hi < 0 then -1 else Poly.query x.p q x.lo x.hi

/-- Its sign less a rational. -/
def cmpRat (x : Alg) (c : Rat) : Int := x.sign ⟨[Surd.ofRat (-c), 1]⟩

/-- -1 where it is below another, 1 above, 0 where they are one number, however each is written. -/
def cmp (x y : Alg) : Int :=
  if y.lo = y.hi then x.cmpRat y.lo
  else if x.lo = x.hi then -(y.cmpRat x.lo)
  else if x.cmpRat y.lo ≤ 0 then -1
  else if x.cmpRat y.hi ≥ 0 then 1
  else
    -- Between the other's two numbers, where its polynomial turns sign once, at the other.
    let s := x.sign y.p
    if s = 0 then 0 else if s = (y.p.eval (Surd.ofRat y.lo)).sign then -1 else 1

/-- Between two numbers half as far apart. -/
def halve (x : Alg) : Alg :=
  if x.lo = x.hi then x
  else
    let m := (x.lo + x.hi) / 2
    let s := (x.p.eval (Surd.ofRat m)).sign
    if s = 0 then ⟨x.p, m, m⟩
    else if s = (x.p.eval (Surd.ofRat x.lo)).sign then ⟨x.p, m, x.hi⟩ else ⟨x.p, x.lo, m⟩

/-- Between two numbers no more than `2^-bits` apart: halved as often as its span has bits above that. -/
def within (x : Alg) (bits : Nat) : Iv :=
  let n := ((x.hi - x.lo) * (2 ^ bits : Nat)).ceil.toNat.log2 + 1
  let y := (List.range n).foldl (fun (y : Alg) _ => y.halve) x
  ⟨y.lo, y.hi⟩

/-- A rational within `2^-bits` of it. -/
def rat (x : Alg) (bits : Nat) : Rat := let i := x.within bits; (i.lo + i.hi) / 2

/-- Between two numbers no further apart than `2^-bits` of the nearer of them to zero: as fine as a float of that
many bits. Zero is told first, as nothing is fine against it. Any other root is no nearer zero than `|aₖ| / size`,
`aₖ` the first of the polynomial's numbers that is not zero (Cauchy's bound, of the polynomial turned end for end);
once the two are within `2^-(bits+1)` of that they are fine enough, which says how many halvings are enough. -/
def fine (x : Alg) (bits : Nat) : Alg :=
  if x.lo = x.hi then x
  else if x.cmpRat 0 = 0 then ⟨x.p, 0, 0⟩
  else
    let low := (x.p.c.find? fun a => a.sign != 0).getD 1
    go bits ((Poly.above (Surd.ofRat (x.hi - x.lo) * x.p.size / low.abs)).log2 + bits + 2) x
where
  go (bits : Nat) : Nat → Alg → Alg
    | 0, y => y
    | fuel + 1, y =>
      let near := min (if y.lo < 0 then -y.lo else y.lo) (if y.hi < 0 then -y.hi else y.hi)
      if y.lo = y.hi || (y.lo * y.hi > 0 && (y.hi - y.lo) * (2 ^ bits : Nat) ≤ near) then y else go bits fuel y.halve

/-- It and a rational more. -/
def shift (x : Alg) (c : Rat) : Alg := ⟨x.p.shift c, x.lo + c, x.hi + c⟩

end Alg

/-- An enclosure of a sum of roots no wider than `2^-bits`. Each term's root is told to `2^-n` and its product
rounded by as much at either end, so a term is `(|q| + 2) 2^-n` wide at most: `n` is as many bits more as the
sum of those comes to. -/
def Surd.within (x : Surd) (bits : Nat) : Iv :=
  let sum : Rat := x.terms.foldl (fun acc (t : Nat × Rat) => acc + (if t.2 < 0 then -t.2 else t.2) + 1) 0
  Iv.ofSurd x (bits + sum.ceil.toNat.log2 + 2)

/-- A number along a curve: a quotient of two sums of roots, the lower of them above zero, or a root of a
polynomial. -/
inductive Num where
  | quot (n d : Surd)
  | root (x : Alg)
deriving Inhabited

namespace Num

/-- -1 where it is below another, 1 above, 0 where they are one number. -/
def cmp : Num → Num → Int
  | quot n d, quot n' d' => (n * d' - n' * d).sign
  | root x, quot n d => x.sign ⟨[-n, d]⟩
  | quot n d, root x => -(x.sign ⟨[-n, d]⟩)
  | root x, root y => x.cmp y

/-- Two rationals it is between. -/
def iv : Num → Iv
  | quot n d => Iv.ofSurd (n / d)
  | root x => ⟨x.lo, x.hi⟩

/-- Two no more than `2^-bits` apart. -/
def within : Num → Nat → Iv
  | quot n d, bits => (n / d).within bits
  | root x, bits => x.within bits

/-- A polynomial it is a root of. -/
def poly : Num → Poly
  | quot n d => ⟨[-n, d]⟩
  | root x => x.p

/-- A rational strictly between it and one above it: between what is known of the two already, where that tells
them apart. Else they are told as finely as tells apart any two roots of the two's polynomials (`Poly.apart`, of
their product with each root once): two that differ by more than `2^-(d-2)`, each known to `2^-d`. -/
def between (a b : Num) : Rat :=
  let amid := fun (i j : Iv) => if i.hi < j.lo then some ((i.hi + j.lo) / 2) else none
  match amid a.iv b.iv with
  | some m => m
  | none =>
    let d := (Poly.mul a.poly b.poly).squarefree.apart + 2
    let i := a.within d; let j := b.within d
    (i.hi + j.lo) / 2

end Num

/-- A surface's polynomial along the line `p + t d`, in `t`. -/
def Surf.onLine (s : Surf) (p d : P3) : Poly :=
  s.poly (α := Poly) ⟨Poly.trim [p.x, d.x], Poly.trim [p.y, d.y], Poly.trim [p.z, d.z]⟩

/-- Where a line meets a surface, as so many `d` from `p`: every place once, in order, and exactly, whatever
the surface's degree. None where the line lies in the surface. -/
def Surf.meetsLine (s : Surf) (p d : P3) : Option (List Alg) := (s.onLine p d).roots

/-- A polynomial in `t` over a power of `1 + t²`: what a surface's polynomial comes to round a closed curve,
`t` the tangent of half the angle. -/
structure Turned where
  num : Poly
  k : Nat

/-- Its top over the `k`-th power, which is no less than its own. -/
def Turned.lift (a : Turned) (k : Nat) : Poly :=
  (List.range (k - a.k)).foldl (fun (p : Poly) _ => Poly.mul p ⟨[1, 0, 1]⟩) a.num

instance : Arith Turned where
  add a b := let k := max a.k b.k; ⟨Poly.add (a.lift k) (b.lift k), k⟩
  sub a b := let k := max a.k b.k; ⟨Poly.sub (a.lift k) (b.lift k), k⟩
  mul a b := ⟨Poly.mul a.num b.num, a.k + b.k⟩
  of c := ⟨Poly.const c, 0⟩

/-- A surface's polynomial round `c + cos θ u + sin θ w`, in `t = tan (θ/2)`, less the power of `1 + t²` it is
over, which is nowhere zero: `cos θ = (1 - t²) / (1 + t²)` and `sin θ = 2 t / (1 + t²)`. -/
def Surf.onRound (s : Surf) (c u w : P3) : Poly :=
  let at_ := fun (c u w : Surd) => (⟨Poly.trim [c + u, w + w, c - u], 1⟩ : Turned)
  (s.poly (α := Turned) ⟨at_ c.x u.x w.x, at_ c.y u.y w.y, at_ c.z u.z w.z⟩).num

/-- Where the closed curve `c + cos θ u + sin θ w` meets a surface: every place once, and exactly, as the
tangent of half its angle, which is from -1 to 1. The angle is from `u` for the half of the curve about `u`
(`false`), and from `-u` for the other half (`true`), so that none is at the tangent's end. None where the
curve lies in the surface. -/
def Surf.meetsRound (s : Surf) (c u w : P3) : Option (List (Bool × Alg)) := do
  let near ← (s.onRound c u w).roots
  let far ← (s.onRound c (-u) (-w)).roots
  return (near.filter fun x => x.cmpRat (-1) ≥ 0 && x.cmpRat 1 ≤ 0).map (fun x => (false, x))
    ++ (far.filter fun x => x.cmpRat (-1) > 0 && x.cmpRat 1 < 0).map (fun x => (true, x))

end LeanKernel
