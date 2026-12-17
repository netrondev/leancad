/-
Whether two surfaces' crossing is an edge anywhere, told exactly, without following it.

On a chart `(u, v)` of one of them the other is a polynomial `f (u, v)`, and the others are polynomials too. Along the
crossing nothing can change but where some `u` has a root of `f` in `v` that is twice a root, or that is a root of
another's polynomial, or where `f`'s first number in `v` is nothing: at the roots in `u` of that number and of the
resultants. Between two of those each root of `f` in `v` goes on with the same sides of all the others, so one `u` there
tells it: there, at each root `v` of `f`, which side of every other surface it is on is the sign of a polynomial at that
root, and whether the recipe hangs on both of the two there is whether the crossing is an edge there.
-/
import LeanKernel.Alg
import LeanKernel.Solid
namespace LeanKernel

/-- A polynomial in `u` and `v`: by its numbers in `v` from the constant up, each a polynomial in `u`. -/
structure Poly2 where
  c : List Poly
deriving Inhabited

namespace Poly2

def trim (l : List Poly) : Poly2 := ⟨(l.reverse.dropWhile (·.isZero)).reverse⟩

def zip0 (f : Poly → Poly → Poly) : List Poly → List Poly → List Poly
  | a :: l, b :: m => f a b :: zip0 f l m
  | l, [] => l.map (f · ⟨[]⟩)
  | [], m => m.map (f ⟨[]⟩ ·)

def mul (p q : Poly2) : Poly2 :=
  trim (p.c.zipIdx.foldl (fun acc (a, i) => zip0 Poly.add acc (List.replicate i ⟨[]⟩ ++ q.c.map (Poly.mul a ·))) [])

instance : Arith Poly2 where
  add p q := trim (zip0 Poly.add p.c q.c)
  sub p q := trim (zip0 Poly.sub p.c q.c)
  mul := mul
  of x := trim [Poly.const x]

/-- `a + b u + d v`. -/
def plane (a b d : Surd) : Poly2 := trim [Poly.trim [a, b], Poly.const d]

/-- At `u = r`: a polynomial in `v`. -/
def at_ (p : Poly2) (r : Rat) : Poly := Poly.trim (p.c.map fun q => q.eval (Surd.ofRat r))

/-- Its slope in `v`. -/
def deriv (p : Poly2) : Poly2 :=
  trim ((p.c.zipIdx.drop 1).map fun (a, i) => Poly.scale (Surd.ofRat (i : Rat)) a)

end Poly2

/-- The determinant of a square of polynomials, by Bareiss's steps, each of whose divisions leaves nothing over. -/
def bareiss (m : Array (Array Poly)) : Poly := Id.run do
  let n := m.size
  let mut m := m
  let mut prev : Poly := Poly.const 1
  let mut flip := false
  for k in [0:n] do
    -- (A row from here down that has a number at `k`, brought up.)
    match (List.range (n - k)).find? (fun i => !((m[k + i]!)[k]!).isZero) with
    | none => return ⟨[]⟩
    | some i =>
      if i != 0 then
        let (a, b) := (m[k]!, m[k + i]!)
        m := (m.set! k b).set! (k + i) a
        flip := !flip
    let piv := (m[k]!)[k]!
    for i in [k + 1:n] do
      let row := m[i]!
      let lead := row[k]!
      let new := (List.range n).toArray.map fun j =>
        if j ≤ k then (⟨[]⟩ : Poly) else (((row[j]!).mul piv).sub (lead.mul ((m[k]!)[j]!)) |>.divMod prev).1
      m := m.set! i new
    prev := piv
  return if n = 0 then Poly.const 1 else (m[n - 1]!)[n - 1]!

/-- The resultant in `v` of two polynomials in `u` and `v`, up to its sign: nothing at a `u` where they share a root in `v`
(or where both their first numbers are nothing). -/
def resultant (f g : Poly2) : Poly :=
  let (a, b) := (f.c.length, g.c.length)
  if a = 0 || b = 0 then ⟨[]⟩
  else if b = 1 then g.c.headD ⟨[]⟩
  else if a = 1 then f.c.headD ⟨[]⟩
  else
    let n := (a - 1) + (b - 1)
    let row := fun (p : Poly2) (shift : Nat) => (List.range n).toArray.map fun j => p.c.getD (j - shift) ⟨[]⟩ |> fun x =>
      if j < shift || j - shift ≥ p.c.length then (⟨[]⟩ : Poly) else x
    bareiss ((List.range (b - 1)).toArray.map (row f) ++ (List.range (a - 1)).toArray.map (row g))

/-- The polynomials a surface's side at a place hangs on, and that side from their signs: -1 within, 1 out, 0 on it.
None of a surface whose side is not told so here. -/
def Surf.sides {α : Type} [Arith α] (s : Surf) (p : V3 α) : Option (List α × (List Int → Int)) :=
  let v := s.poly p
  match s with
  | .plane .. | .sphere .. | .cyl .. | .quad .. => some ([v], fun l => l.headD 0)
  | .cone c a _ => some ([v, (V3.of a).dot (p - V3.of c)], fun l => if l.getD 1 0 < 0 then 1 else l.headD 0)
  | .torus c _ R r => some ([v, Surf.twice c R r p], fun l =>
      let (v, k) := (l.headD 0, l.getD 1 0)
      if R.sign < 0 then (if k < 0 then -v else if k = 0 && v = 0 then 0 else 1) else if k < 0 then -1 else v)
  | _ => none

/-- A fraction: a polynomial in `u` and `v` over `(1 + u²)^a (1 + v²)^b`, which is above zero, so that its sign is its
numerator's. -/
structure Frac2 where
  num : Poly2
  a : Nat
  b : Nat
deriving Inhabited

namespace Frac2

def pow (p : Poly2) : Nat → Poly2
  | 0 => Arith.of 1
  | n + 1 => Poly2.mul p (pow p n)

def lift (x : Frac2) (a b : Nat) : Poly2 :=
  Poly2.mul x.num (Poly2.mul (pow ⟨[Poly.trim [1, 0, 1]]⟩ (a - x.a)) (pow (Poly2.trim [Poly.const 1, ⟨[]⟩, Poly.const 1]) (b - x.b)))

instance : Arith Frac2 where
  add x y := let (a, b) := (max x.a y.a, max x.b y.b); ⟨lift x a b + lift y a b, a, b⟩
  sub x y := let (a, b) := (max x.a y.a, max x.b y.b); ⟨lift x a b - lift y a b, a, b⟩
  mul x y := ⟨Poly2.mul x.num y.num, x.a + y.a, x.b + y.b⟩
  of c := ⟨Arith.of c, 0, 0⟩

/-- Without the factors `1 + v²` and `1 + u²` its numerator has, which are above zero: where `cos² + sin² = 1` is left
in it they are there to no end, and twice over they would be taken for a crossing that touches. -/
def reduce (x : Frac2) : Frac2 := Id.run do
  let mut x := x
  -- (Each step takes one of them away, so there are no more steps than the two powers.)
  for _ in [0:x.b] do
    -- `1 + v²` into its numerator, from the top down, if it goes with nothing over.
    let mut c := x.num.c.toArray
    let n := c.size
    let mut q : Array Poly := Array.replicate (n - 2) ⟨[]⟩
    for i in [0:n - 2] do
      let k := n - 1 - i
      q := q.set! (k - 2) c[k]!
      c := c.set! (k - 2) (c[k - 2]!.sub c[k]!)
    if n < 3 || !c[0]!.isZero || !c[1]!.isZero then break
    x := ⟨Poly2.trim q.toList, x.a, x.b - 1⟩
  for _ in [0:x.a] do
    let parts := x.num.c.map fun p => p.divMod (Poly.trim [1, 0, 1])
    if x.num.c.isEmpty || parts.any (!·.2.isZero) then break
    x := ⟨Poly2.trim (parts.map (·.1)), x.a - 1, x.b⟩
  return x

/-- `u` and `v`; the cosine and sine of the angle whose half's tangent is `u`, and of `v`'s. -/
def U : Frac2 := ⟨⟨[Poly.trim [0, 1]]⟩, 0, 0⟩
def V : Frac2 := ⟨Poly2.trim [⟨[]⟩, Poly.const 1], 0, 0⟩
def cosU : Frac2 := ⟨⟨[Poly.trim [1, 0, -1]]⟩, 1, 0⟩
def sinU : Frac2 := ⟨⟨[Poly.trim [0, 2]]⟩, 1, 0⟩
def cosV : Frac2 := ⟨Poly2.trim [Poly.const 1, ⟨[]⟩, Poly.const (-1)], 0, 1⟩
def sinV : Frac2 := ⟨Poly2.trim [⟨[]⟩, Poly.const 2], 0, 1⟩

end Frac2

/-- A surface as a chart, its places by `u` and `v`, the lines `u` fixed what is swept: a plane by two ways in it, a
cylinder or a cone by the angle about its axis and how far along, a ball or a ring by two angles. None of others. -/
def Surf.chart (s : Surf) : Option (V3 Frac2) := do
  let of := fun (p : P3) => (V3.of p : V3 Frac2)
  let k := fun (x : Frac2) (p : P3) => (of p).smul x
  match s with
  | .plane n d =>
    let (x, y, z) := (n.x.abs, n.y.abs, n.z.abs)
    -- (Across the axis it is least along.)
    let e : P3 := if !Surd.lt y x && !Surd.lt z x then vec 1 0 0 else if !Surd.lt z y then vec 0 1 0 else vec 0 0 1
    let u := n.cross e
    some (of (n.smul (d / n.dot n)) + k Frac2.U u + k Frac2.V (n.cross u))
  | .cyl c a r2 =>
    let (z, u, v) ← (cylFrame a r2).toOption
    some (of c + k Frac2.cosU u + k Frac2.sinU v + k Frac2.V z)
  | .cone c a k2 =>
    let (z, u, v) ← (cylFrame a 1).toOption
    let t ← k2.root?
    some (of c + (of z + (k Frac2.cosU u + k Frac2.sinU v).smul (Arith.of t)).smul Frac2.V)
  | .sphere c r2 =>
    let (z, u, v) ← (cylFrame (vec 0 0 1) 1).toOption
    let ρ ← r2.root?
    some (of c + ((k Frac2.cosU u + k Frac2.sinU v).smul Frac2.cosV + k Frac2.sinV z).smul (Arith.of ρ))
  | .torus c a R r =>
    let (z, u, v) ← (cylFrame a 1).toOption
    some (of c + (k Frac2.cosU u + k Frac2.sinU v).smul (Arith.of R + Frac2.cosV * Arith.of r) + k (Frac2.sinV * Arith.of r) z)
  | _ => none

/-- Which of two surfaces to chart: the one whose chart is the plainest. -/
def Surf.chartRank : Surf → Nat
  | .plane .. => 0 | .cyl .. => 1 | .cone .. => 2 | .sphere .. => 3 | .torus .. => 4 | _ => 5

/-- What is left of a recipe where some sides are told: its value, or a recipe in the rest. -/
def Rule.part (side : Nat → Option Bool) : Rule → Sum Bool Rule
  | .lit i flip => match side i with | some b => .inl (b != flip) | none => .inr (.lit i flip)
  | .all l =>
    if l.any (fun (i, flip) => side i == some flip) then .inl false
    else match l.filter (fun (i, _) => (side i).isNone) with
      | [] => .inl true
      | l => .inr (.all l)
  | .or a b => match a.part side, b.part side with
    | .inl true, _ | _, .inl true => .inl true
    | .inl false, x | x, .inl false => x
    | .inr a, .inr b => .inr (.or a b)
  | .and a b => match a.part side, b.part side with
    | .inl false, _ | _, .inl false => .inl false
    | .inl true, x | x, .inl true => x
    | .inr a, .inr b => .inr (.and a b)
  | .but a b => match a.part side, b.part side with
    | .inl false, _ | _, .inl true => .inl false
    | x, .inl false => x
    | .inl true, .inr b => .inr (.but (.all []) b)
    | .inr a, .inr b => .inr (.but a b)

/-- The surfaces a recipe asks for. -/
def Rule.uses : Rule → List Nat
  | .lit i _ => [i]
  | .all l => l.map (·.1)
  | .or a b | .and a b | .but a b => a.uses ++ b.uses

/-- A coordinate's numerator less its denominator times `q`: of one sign with the coordinate less `q`. -/
def Frac2.less (x : Frac2) (q : Rat) : Poly2 :=
  x.num - Poly2.mul (Poly2.mul (Frac2.pow ⟨[Poly.trim [1, 0, 1]]⟩ x.a) (Frac2.pow (Poly2.trim [Poly.const 1, ⟨[]⟩, Poly.const 1]) x.b))
    (Arith.of (Surd.ofRat q))

/-- The sides of a box, each as what is above zero within it. -/
def Box.sides (pt : V3 Frac2) (b : Box) : List Poly2 :=
  [(pt.x, b.lo.1, b.hi.1), (pt.y, b.lo.2.1, b.hi.2.1), (pt.z, b.lo.2.2, b.hi.2.2)].flatMap fun (x, lo, hi) =>
    [x.less lo, Arith.of (-1 : Surd) * x.less hi]

/-- `x` with `√q` turned to `-√q`, `q` a prime under its roots. -/
def Flat.flip (q : Nat) (x : Flat) : Flat := let (a, b) := Flat.part q x; a - b * ⟨[(q, 1)]⟩

/-- How many roots are written in it, those within others and the primes under them too: no fewer than the
different roots it has. -/
def Surd.weight : Surd → Nat
  | .flat x => x.primes
  | .ext a b r => a.weight + b.weight + r.weight + 1

/-- A polynomial with rational numbers, and every root of `p` a root of it, unless `p` is nothing: `p` times what
it becomes with a root's sign turned, from the last root down, so that each such step leaves out one root. (The last root
`√r` of a number `a + b√r` is in none of the roots before it, so turning it is `a - b√r`; once none but the
roots of whole numbers are left, a prime `q` under them is turned.) A root that cannot be left out stays in
it, a polynomial `p` divides all the same. -/
def Poly.norm (p : Poly) : Poly :=
  let rec go : Nat → Poly → Poly
    | 0, p => p
    | fuel + 1, p =>
      let tops := p.c.filterMap fun x => match x with | .ext _ _ r => some r | _ => none
      let turned : Option (List Surd) := match tops with
        | t :: ts =>
          let r := ts.foldl (fun m s => if m.before s then s else m) t
          some (p.c.map fun x => match x with | .ext a b s => if s == r then .ext a (-b) s else x | _ => x)
        | [] => (p.c.findSome? fun x => match x with | .flat y => y.prime? | _ => none).map fun q =>
          p.c.map fun x => match x with | .flat y => .flat (y.flip q) | _ => x
      match turned with
      | none => p
      | some c => let n := p.mul (Poly.trim c); if n.isZero then p else go fuel n
  go (p.c.foldl (fun n x => n + x.weight) 0) p

/-! ### Roots told apart with whole numbers

Where a decision only needs rationals between the roots of some polynomials, not the roots themselves, each polynomial is
made one with rational numbers that has all its roots (`Poly.norm`), and then one with whole numbers. Its remainders are
kept small by taking out what their numbers share: each is then a positive multiple of the remainder, of the same sign
everywhere, so that Sturm's count of the turns of sign is the same. -/

namespace ZPoly

def trim (p : List Int) : List Int := (p.reverse.dropWhile (· == 0)).reverse
def lead (p : List Int) : Int := p.getLast?.getD 0
/-- Its numbers over what they all share, which is above zero. -/
def prim (p : List Int) : List Int :=
  let g := p.foldl (fun g a => Nat.gcd g a.natAbs) 0
  if g ≤ 1 then p else p.map (· / (g : Int))
def deriv (p : List Int) : List Int := (p.zipIdx.drop 1).map fun (a, i) => a * i
/-- The sum of its numbers' sizes. -/
def size (p : List Int) : Nat := p.foldl (· + ·.natAbs) 0

/-- `q`, `r` and `k` with `lead b ^ k * a = q * b + r`, `r` of lower degree than `b`, which is not nothing. -/
def pdiv (a b : List Int) : List Int × List Int × Nat :=
  let n := b.length
  let lb := lead b
  let rec go : Nat → List Int → List Int → Nat → List Int × List Int × Nat
    | 0, q, r, k => (q, r, k)
    | fuel + 1, q, r, k =>
      if r.length < n then (q, r, k) else
        let s := r.length - n
        let lr := lead r
        let t := (List.range r.length).map fun i => r[i]! * lb - (if i < s then 0 else lr * b[i - s]!)
        let q := (List.range (max q.length (s + 1))).map fun i => q.getD i 0 * lb + (if i = s then lr else 0)
        go fuel q (trim (t.take (r.length - 1))) (k + 1)
  go (a.length + 1) [] (trim a) 0

/-- Sturm's chain of `a` and `b`: after any two the next is a positive multiple of what the first leaves over the
second, its sign turned (`|lead b| ^ k * a + c * next = ±q * b`, `c` above zero). The last is what divides both. -/
def chain (a b : List Int) : List (List Int) :=
  let rec go : Nat → List Int → List Int → List (List Int)
    | 0, a, _ => [a]
    | fuel + 1, a, b =>
      if b.isEmpty then [a] else
        let (_, r, k) := pdiv a b
        let flip := lead b < 0 && k % 2 == 1
        a :: go fuel b (prim (r.map fun x => if flip then x else -x))
  go (b.length + 1) (trim a) (trim b)

/-- Its sign at `x`: that of `x.den ^ degree` times its value, a whole number. -/
def signAt (p : List Int) (x : Rat) : Int :=
  (p.reverse.foldl (fun (acc : Int × Int) c => (acc.1 * x.num + c * acc.2, acc.2 * x.den)) (0, 1)).1.sign

/-- How many more turns of sign a chain has at `a` than at `b`: its first's roots between them, neither a root. -/
def lost (ch : List (List Int)) (a b : Rat) : Int :=
  (Poly.changes (ch.map (signAt · a)) : Int) - Poly.changes (ch.map (signAt · b))

/-- It without its roots that are more than once. -/
def once (p : List Int) : List Int :=
  let g := (chain p (deriv p)).getLast?.getD p
  if g.length ≤ 1 then prim p else prim (pdiv p g).1

/-- `d` such that no two roots of `p`, which has whole numbers, degree no more than `n` and none twice, are within `2^-d`
of each other, where its numbers' sizes sum to no more than `m`: by Mahler's bound `√(3|D|) / (n^(n/2+1) M^(n-1))`, its
discriminant `D` a whole number not nothing and its measure `M` no more than `m`. -/
def bits (n m : Nat) : Nat := ((n + 2) * (n.log2 + 1) + 1) / 2 + (n - 1) * (m.log2 + 1) + 1

/-- A root of `p`: the one it has between `lo` and `hi`, neither of them a root, or `lo` where they are one. `ch` is the
chain of `p` and its slope, and `p` has no root twice. -/
structure Root where
  p : List Int
  ch : List (List Int)
  lo : Rat
  hi : Rat

/-- The roots between `a` and `b`, neither of them a root, in rising order. -/
def isolate : Nat → List Int → List (List Int) → Rat → Rat → Option (List Root)
  | 0, _, _, _, _ => none
  | fuel + 1, p, ch, a, b =>
    let n := lost ch a b
    if n ≤ 0 then some []
    else if n = 1 then some [⟨p, ch, a, b⟩]
    else
      let m := (a + b) / 2
      if signAt p m == 0 then
        let rest := prim (pdiv p [-m.num, (m.den : Int)]).1
        let rch := chain rest (deriv rest)
        match isolate fuel rest rch a m, isolate fuel rest rch m b with
        | some l, some r => some (l ++ [⟨p, ch, m, m⟩] ++ r)
        | _, _ => none
      else match isolate fuel p ch a m, isolate fuel p ch m b with
        | some l, some r => some (l ++ r)
        | _, _ => none

/-- Every real root, each once. (Cauchy: none is as far from nothing as one more than its numbers' sizes over the first's;
halving the span between till it is below `2^-bits` parts them all.) -/
def roots (p : List Int) : Option (List Root) :=
  let p := once (trim p)
  if p.length ≤ 1 then some [] else
    let reach : Nat := size p / (lead p).natAbs + 2
    isolate ((2 * reach).log2 + bits (p.length - 1) (size p) + 2) p (chain p (deriv p)) (-(reach : Rat)) reach

/-- The half of its span the root is in. -/
def Root.halve (x : Root) : Root :=
  if x.lo == x.hi then x else
    let m := (x.lo + x.hi) / 2
    let s := signAt x.p m
    if s == 0 then { x with lo := m, hi := m } else if s == signAt x.p x.lo then { x with lo := m } else { x with hi := m }

/-- Two roots each narrowed till they are apart, or nothing where they are one. Both are roots of what divides the
product of their polynomials and has no root twice, whose degree is no more than theirs together and whose measure no more
than their sizes' product: halved till below `2^-bits` of that, they are apart, or one if both are a root of what their
polynomials share, `g`, which has no other root near them. (None where that is not so, which it is.) -/
def Root.sep (x y : Root) : Option (Option (Root × Root)) :=
  let g := prim ((chain x.p y.p).getLast?.getD x.p)
  let gch := chain g (deriv g)
  let onG := fun (x : Root) => if x.lo == x.hi then signAt g x.lo == 0 else lost gch x.lo x.hi == 1
  let same := fun (x y : Root) =>
    if x.lo == x.hi then (if y.lo == y.hi then x.lo == y.lo else y.lo < x.lo && x.lo < y.hi && signAt y.p x.lo == 0)
    else if y.lo == y.hi then x.lo < y.lo && y.lo < x.hi && signAt x.p y.lo == 0
    else g.length > 1 && onG x && onG y && lost gch (min x.lo y.lo) (max x.hi y.hi) == 1
  let wide := max (x.hi - x.lo) (y.hi - y.lo)
  let rec go : Nat → Root → Root → Option (Option (Root × Root))
    | 0, _, _ => none
    | fuel + 1, x, y =>
      if x.hi < y.lo || y.hi < x.lo then some (some (x, y))
      else if same x y then some none
      else go fuel x.halve y.halve
  go (wide.ceil.toNat.log2 + bits (x.p.length + y.p.length - 2) (size x.p * size y.p) + 3) x y

/-- Where `x` is apart from all of some that are apart from one another: with them narrowed, and without it where one of
them is it. -/
def place (x : Root) : List Root → Option (Option Root × List Root)
  | [] => some (some x, [])
  | y :: ys => match x.sep y with
    | none => none
    | some none => some (none, y :: ys)
    | some (some (x, y)) => do let (x, ys) ← place x ys; some (x, y :: ys)

/-- With whole numbers, where its numbers are rational. -/
def ofPoly (p : Poly) : Option (List Int) := do
  let qs ← p.c.mapM (·.rat?)
  let d := qs.foldl (fun d q => d.lcm q.den) 1
  return trim (qs.map fun q => q.num * ((d / q.den : Nat) : Int))

end ZPoly

/-- The rationals between the roots of some polynomials, one before them and one after: one in each span they leave.
Each polynomial's roots are found alone, narrowed as far as enclosures tell, and all of them put in order exactly.
Where two neighbours' intervals still meet,
both are narrowed below half the distance two roots of the least common multiple of their polynomials can be apart,
by Mahler's bound, and so come apart. -/
def samples (polys : List Poly) : Option (List Rat) := do
  if polys.any (·.isZero) then none
  let rs := ((← polys.mapM Poly.roots).flatten.map Alg.tight |>.mergeSort fun x y => x.cmp y ≤ 0).foldr
    (fun x acc => match acc with | y :: _ => if x.cmp y == 0 then acc else x :: acc | [] => [x]) []
  let some first := rs.head? | return [0]
  let some last := rs.getLast? | return [0]
  let mid := (rs.zip (rs.drop 1)).map fun (x, y) =>
    if x.hi < y.lo then (x.hi + y.lo) / 2 else
      let l := (Poly.divMod (x.p * y.p) ((Poly.chain x.p y.p).getLast?.getD (Poly.const 1))).1
      let bits := Poly.apart l (Poly.chain l l.deriv) + 1
      ((x.narrow bits).hi + (y.narrow bits).lo) / 2
  pure ([((first.lo.floor - 1 : Int) : Rat)] ++ mid ++ [((last.hi.ceil + 1 : Int) : Rat)])

/-- In a box, the sides of the rest of the surfaces that are one all over it, and those of the rest the recipe still asks
for with those told: none where it does not ask for both of the two. -/
def openIn (tab : List Surf) (rule : Rule) (i j : Nat) (all : Box) : Option (List (Nat × Bool) × List (Surf × Nat)) :=
  let rest := (tab.zipIdx.filter fun (_, k) => k != i && k != j)
  let fixed := rest.filterMap fun (s, k) => (s.sideIv all.ivs).map (k, ·)
  let left := match rule.part (fun k => fixed.lookup k) with
    | .inl _ => []
    | .inr r => r.uses
  if !(left.contains i && left.contains j) then none
  else some (fixed, rest.filter fun (_, k) => (fixed.lookup k).isNone && left.contains k)

/-- Whether the crossing of the `i`th and `j`th surfaces is an edge nowhere in a box: `some true` where that is shown,
`some false` where at some place of it there the recipe hangs on both, none where it is not told. The `i`th is charted.
Those whose side is one all over the box only tell that side; first it is asked whether the recipe there asks for both,
then whether the crossing comes into the box at all, which the others have nothing to do with. -/
def noEdgeIn (tab : List Surf) (rule : Rule) (i j : Nat) (all : Box) : Option Bool := do
  -- With the sides told that are one all over the box, the recipe left asks for some of the rest only, and if not for
  -- both of the two, nothing here hangs on both.
  let some (fixed, open_) := openIn tab rule i j all | return true
  let pt ← (← tab[i]?).chart
  let (sl, sside) ← (← tab[i]?).sides pt
  let (tl, tside) ← (← tab[j]?).sides pt
  let F := (← tl.head?).reduce
  let f := F.num
  -- (What the chart leaves out, the line `u` at its end and the place `v` at its end on each line, the crossing has only
  -- some places of: else it is not told.)
  if F.a > 0 && !(f.c.any fun q => !(Poly.trim (q.c.drop (2 * F.a))).isZero) then none
  if F.b > 0 && f.c.length ≠ 2 * F.b + 1 then none
  let walls := Box.sides pt all
  -- Its places in the box on both surfaces, at each `u` of some.
  let on := fun (us : List Rat) => us.mapM fun u => do
    let roots ← (f.at_ u).roots
    -- The signs of each polynomial at all the roots at once, so that what tells them is made once.
    let signs := fun (p : Poly2) => Alg.signs (p.at_ u) roots
    let (ws, ss, ts) := (walls.map signs, sl.map (signs ·.num), tl.map (signs ·.num))
    let at_ := fun (l : List (List Int)) (n : Nat) => l.map (·.getD n 0)
    return (u, (roots.zipIdx.filter fun (_, n) =>
      (at_ ws n).all (· ≥ 0) && sside (at_ ss n) = 0 && tside (at_ ts n) = 0).map (·.1))
  -- Where the crossing itself can come into the box or leave it, or its pieces meet.
  let own := [Poly.trim (f.c.getLast?.toList.flatMap (·.c)), resultant f f.deriv] ++
    ((sl.drop 1 ++ tl.drop 1).map (·.reduce.num) ++ walls.filter (fun w => w.c.length > 1 || w.c.any (·.degree > 0))).map (resultant f)
  if (← on (← samples own)).all (·.2.isEmpty) then return true
  let others ← open_.mapM fun (s, k) => do
    let (l, side) ← s.sides pt
    return (k, l.map (·.reduce.num), side)
  -- And where it can cross another.
  let found ← on (← samples (own ++ (others.flatMap (·.2.1)).map (resultant f)))
  let mut edge := false
  for (u, roots) in found do
    let signs := others.map fun (_, l, _) => l.map fun (p : Poly2) => Alg.signs (p.at_ u) roots
    for n in List.range roots.length do
      let sides ← (others.zip signs).mapM fun ((k, _, side), (l : List (List Int))) => do
        let s := side (l.map (·.getD n 0))
        if s = 0 then none
        return (k, decide (s < 0))
      let within := fun (x y : Bool) (k : Nat) =>
        if k = i then x else if k = j then y else ((sides.lookup k).orElse fun _ => fixed.lookup k).getD false
      let on := fun (x y : Bool) => rule.eval (within x y)
      if (on true false != on false false || on true true != on false true) &&
          (on false true != on false false || on true true != on true false) then edge := true
  return !edge

/-- The same in each of some boxes, charting the plainer of the two. -/
def noEdge (tab : List Surf) (rule : Rule) (i j : Nat) (boxes : List Box) : Option Bool := do
  let (s, t) := (← tab[i]?, ← tab[j]?)
  let (i, j) := if t.chartRank < s.chartRank then (j, i) else (i, j)
  -- (A box is halved while each half leaves fewer surfaces open than it: so no more often than it leaves open.)
  let count := fun (b : Box) => ((openIn tab rule i j b).map (·.2.length)).getD 0
  let rec split : Nat → Box → Option Bool
    | 0, b => noEdgeIn tab rule i j b
    | fuel + 1, b =>
      let n := count b
      let halves := b.halves
      if n > 0 && halves.all (count · < n) then do return (← halves.mapM (split fuel)).all id
      else noEdgeIn tab rule i j b
  let each ← boxes.mapM fun b => split (count b) b
  return each.all id

end LeanKernel
