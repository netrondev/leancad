/-
Crossings that are no line, circle or ellipse.

Such a curve is what it is by definition: the points two surfaces share. It is followed along
one of them by that surface's own lines or circles, one for each `u`. On each the other surface
leaves a polynomial, whose roots are the curve's points there; the curve turns back, crosses
itself or ends only where two roots run together or one leaves, and between two such `u` each
root goes on by itself, a smooth arc. (So the arcs are found from the polynomials' roots, and no
loop is missed for falling between two steps but one smaller than is looked for between them.)

The numbers here are floating point: an arc's points are good to about 10⁻¹², the cubics
between them to 10⁻⁹ or so. Which pieces are edges is told as of every curve, by the sides of the
surfaces about them.
-/
import LeanKernel.Surf
namespace LeanKernel

open scoped FloatConst

/-! ### Numbers -/

/-- To the last bit or two, also where its terms all but cancel: where they do, they are summed as whole numbers. -/
def Surd.float (x : Surd) : Float :=
  let (sum, size) := x.terms.foldl (fun ((s, m) : Float × Float) (n, q) =>
    let t := rootFloat n q; (s + t, m + t.abs)) (0, 0)
  if size.isFinite && 2 * sum.abs ≥ size then sum else
    let (m, p) := x.scaled
    let (a, k) := m.natAbs.cut
    let a := a.scaleB (k - p)
    if m < 0 then -a else a

/-- The very number a float is. -/
def floatRat (x : Float) : Rat :=
  if x == 0 || !x.isFinite then 0 else
    let (m, e) := x.abs.frExp
    let n : Nat := (m.scaleB 53).toUInt64.toNat
    let q : Rat := if e ≥ 53 then ((n * 2 ^ (e - 53).toNat : Nat) : Rat) else mkRat n (2 ^ (53 - e).toNat)
    if x < 0 then -q else q

instance : Arith Float := { of := Surd.float }
abbrev F3 := V3 Float
def F3.len (a : F3) : Float := (V3.dot a a).sqrt
def F3.unit (a : F3) : F3 := V3.smul (1 / F3.len a) a
def P3.float (p : P3) : F3 := V3.of p
def F3.exact (p : F3) : P3 := ⟨Surd.ofRat (floatRat p.x), Surd.ofRat (floatRat p.y), Surd.ofRat (floatRat p.z)⟩

/-- `c₀ + c₁ ε + c₂ ε²` in floats. -/
structure JetF where
  c0 : Float
  c1 : Float
  c2 : Float
deriving Inhabited

instance : Arith JetF where
  add a b := ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2⟩
  sub a b := ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2⟩
  mul a b := ⟨a.c0 * b.c0, a.c0 * b.c1 + a.c1 * b.c0, a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0⟩
  of c := ⟨Surd.float c, 0, 0⟩

def alongF (p d e : F3) : V3 JetF := ⟨⟨p.x, d.x, e.x⟩, ⟨p.y, d.y, e.y⟩, ⟨p.z, d.z, e.z⟩⟩

/-- A surface's polynomial with its numbers as floats, worked out once for however many places it is asked at. `w` is the
place from `c`. -/
inductive Held where
  /-- `n · p - d` -/
  | flat (n : F3) (d : Float)
  /-- `w · w - k (a · w)² - r` -/
  | round (c a : F3) (k r : Float)
  /-- `(w · w + e)² - f (w · w - k (a · w)²)` -/
  | ring (c a : F3) (e f k : Float)
  /-- `w · w - k h² - q h - p`, `h = j (a · w)` -/
  | quad (c a : F3) (j k q p : Float)
  /-- `x² + y² + z² - 1`, or `z - x y`, of `x = i (u · w)`, `y = j (v · w)`, `z = k (t · w)` -/
  | axes (c u v t : F3) (i j k : Float) (saddle : Bool)

def Surf.held (s : Surf) : Held :=
  match s with
  | .plane n d => .flat (P3.float n) (Surd.float d)
  | .sphere c r2 => .round (P3.float c) ⟨0, 0, 0⟩ 0 (Surd.float r2)
  | .cyl c a r2 => .round (P3.float c) (P3.float a) (Surd.float (1 / a.dot a)) (Surd.float r2)
  | .cone c a k2 => .round (P3.float c) (P3.float a) (Surd.float ((1 + k2) / a.dot a)) 0
  | .torus c a R r =>
    .ring (P3.float c) (P3.float a) (Surd.float (R * R - r * r)) (Surd.float (4 * R * R)) (Surd.float (1 / a.dot a))
  | .quad c a p q s =>
    .quad (P3.float c) (P3.float a) (Surd.float (1 / a.dot a)) (Surd.float (a.dot a + s)) (Surd.float q) (Surd.float p)
  | .tube c u w =>
    let a := u.cross w
    let m := w.cross a
    let n := a.cross u
    .axes (P3.float c) (P3.float m) (P3.float n) ⟨0, 0, 0⟩ (Surd.float (1 / u.dot m)) (Surd.float (1 / w.dot n)) 0 false
  | .egg c u v w => .axes (P3.float c) (P3.float u) (P3.float v) (P3.float w)
      (Surd.float (1 / u.dot u)) (Surd.float (1 / v.dot v)) (Surd.float (1 / w.dot w)) false
  | .saddle c u v w => .axes (P3.float c) (P3.float u) (P3.float v) (P3.float w)
      (Surd.float (1 / u.dot u)) (Surd.float (1 / v.dot v)) (Surd.float (1 / w.dot w)) true

/-- What `Surf.poly` is, in floats or their jets. -/
def Held.poly {α : Type} [Arith α] (of : Float → α) (s : Held) (p : V3 α) : α :=
  let all := fun (a : F3) => (⟨of a.x, of a.y, of a.z⟩ : V3 α)
  match s with
  | .flat n d => (all n).dot p - of d
  | .round c a k r =>
    let w := p - all c
    let h := (all a).dot w
    w.dot w - of k * (h * h) - of r
  | .ring c a e f k =>
    let w := p - all c
    let h := (all a).dot w
    let w2 := w.dot w
    let s := w2 + of e
    s * s - of f * (w2 - of k * (h * h))
  | .quad c a j k q r =>
    let w := p - all c
    let h := of j * (all a).dot w
    w.dot w - of k * (h * h) - of q * h - of r
  | .axes c u v t i j k saddle =>
    let w := p - all c
    let x := of i * (all u).dot w
    let y := of j * (all v).dot w
    let z := of k * (all t).dot w
    if saddle then z - x * y else x * x + y * y + z * z - of 1

def Held.at_ (s : Held) (p : F3) : Float := s.poly (α := Float) id p

def Held.grad (s : Held) (p : F3) : F3 :=
  match s with
  | .flat n _ => n
  | .round c a k _ => let w := p - c; (w - a.smul (k * a.dot w)).smul 2
  | .ring c a e f k =>
    let w := p - c
    w.smul (4 * (w.dot w + e)) - (w - a.smul (k * a.dot w)).smul (2 * f)
  | .quad c a j k q _ => let w := p - c; w.smul 2 - a.smul (j * (2 * k * (j * a.dot w) + q))
  | .axes c u v t i j k saddle =>
    let w := p - c
    let x := i * u.dot w; let y := j * v.dot w; let z := k * t.dot w
    if saddle then t.smul k - (v.smul (x * j) + u.smul (y * i)) else (u.smul (x * i) + v.smul (y * j) + t.smul (z * k)).smul 2

/-- About how far a point is from a surface, above zero out of it. -/
def Held.away (s : Held) (p : F3) : Float :=
  let f := s.at_ p
  let g := F3.len (s.grad p)
  if f.abs ≤ 1e-30 then 0 else if g ≤ 1e-12 then f else f / g

def Surf.gradF (s : Surf) (p : F3) : F3 := s.held.grad p

/-! ### Roots -/

abbrev Cx := Float × Float
def Cx.mul (a b : Cx) : Cx := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)
def Cx.div (a b : Cx) : Cx :=
  let d := b.1 * b.1 + b.2 * b.2
  ((a.1 * b.1 + a.2 * b.2) / d, (a.2 * b.1 - a.1 * b.2) / d)
def Cx.sub (a b : Cx) : Cx := (a.1 - b.1, a.2 - b.2)
def Cx.add (a b : Cx) : Cx := (a.1 + b.1, a.2 + b.2)
def Cx.abs (a : Cx) : Float := (a.1 * a.1 + a.2 * a.2).sqrt

/-- All roots of a polynomial, its coefficients from the constant up (Aberth's way). -/
def allRoots (given_ : Array Cx) : Array Cx := Id.run do
  let size : Float := given_.foldl (fun (m : Float) x => max m (Cx.abs x)) 0
  let mut cut := given_
  for _ in [0:given_.size] do if cut.size > 1 && Cx.abs cut.back! ≤ 1e-13 * size then cut := cut.pop
  let n := cut.size - 1
  if n = 0 then return #[]
  let lead := cut.back!
  let c := cut.map (Cx.div · lead)
  let reach : Float := 1 + c.pop.foldl (fun (m : Float) x => max m (Cx.abs x)) 0
  let sizes : Float := (Array.range n).foldl (fun (m : Float) i => max m ((Cx.abs c[i]!).pow (1 / (n - i).real))) 0
  let reach : Float := min reach (2.0 * sizes + 1e-300)
  let mut z : Array Cx := (Array.range n).map fun i =>
    let t := 0.4 + 6.283185307179586 * i.real / n.real
    (0.6 * reach * t.cos, 0.6 * reach * t.sin)
  for _ in [0:80] do
    let mut moved := 0.0
    for i in [0:n] do
      let x := z[i]!
      let mut f : Cx := (1, 0)
      let mut d : Cx := (0, 0)
      for k in [0:n] do
        d := Cx.add (Cx.mul d x) f
        f := Cx.add (Cx.mul f x) c[n - 1 - k]!
      if Cx.abs f == 0 then continue
      let w := Cx.div d f
      let mut s : Cx := (0, 0)
      for j in [0:n] do
        if j ≠ i then
          let e := Cx.sub x z[j]!
          if Cx.abs e > 0 then s := Cx.add s (Cx.div (1, 0) e)
      let step := Cx.div (1, 0) (Cx.sub w s)
      if step.1.isFinite && step.2.isFinite then
        z := z.set! i (Cx.sub x step)
        moved := max moved (Cx.abs step / (1e-300 + reach))
    if moved < 1e-16 then break
  return z

/-! ### A surface by its lines or circles -/

/-- One of the lines or circles a surface is made of. -/
inductive Fibre where
  | line (p v : F3) (lo hi : Float)
  | ring (c e f : F3)
deriving Inhabited

def Fibre.at_ : Fibre → Float → F3
  | .line p v .., t => p + v.smul t
  | .ring c e f, t => c + e.smul t.cos + f.smul t.sin

/-- A root of the other surface's polynomial on a fibre: where, how far off the real ones it lies,
and whether it is two run together. -/
structure Hit where
  v : Float
  off : Float
  twin : Bool
deriving Inhabited

def tau : Float := 6.283185307179586

/-- Every root on a fibre of a function of degree `deg` in the point's own numbers, a pair that is
not real as one. A root is taken as twins where two lie within `near`. -/
def Fibre.hits (g : Fibre) (f : F3 → Float) (deg : Nat) (near : Float := 1e-7) : Array Hit := Id.run do
  let mut found : Array Hit := #[]
  match g with
  | .line _ _ lo hi =>
    let xs := (Array.range (deg + 1)).map fun i => (3.141592653589793 * (i.real + 0.5) / (deg + 1).real).cos
    -- By its values at `deg + 1` places up to `h` about `m`: the roots, as so many `h` from there.
    let about : Float → Float → Array Cx := fun m h => Id.run do
      -- (Newton's differences, then the powers.)
      let mut d : Array Float := xs.map fun x => f (g.at_ (m + h * x))
      for k in [1:deg + 1] do
        for i' in [0:deg + 1 - k] do
          let i := deg - i'
          d := d.set! i ((d[i]! - d[i - 1]!) / (xs[i]! - xs[i - k]!))
      let mut c : Array Float := #[d[deg]!]
      for k' in [0:deg] do
        let k := deg - 1 - k'
        -- c ← c (x - xₖ) + dₖ
        let mut e := (Array.replicate (c.size + 1) 0.0)
        for i in [0:c.size] do
          e := e.set! (i + 1) (e[i + 1]! + c[i]!)
          e := e.set! i (e[i]! - xs[k]! * c[i]!)
        c := e.set! 0 (e[0]! + d[k]!)
      return allRoots (c.map fun x => (x, 0))
    let wide := (hi - lo) / 2
    let mut m := (lo + hi) / 2
    let mut h := wide
    let mut roots := about m h
    -- Where all lie near one another, as on a slender solid, values from far off do not tell them apart (they are a power of
    -- how far off larger): so they are looked for again from where they are. But not so near that what `f` is
    -- rounded by, some 10⁻¹⁶ of what it is far off, is no longer small beside its values: two that touch stay so.
    let least := wide * 32 * (1e-16 : Float).pow (1 / deg.real)
    for _ in [0:4] do
      if roots.size < 2 then break
      let a := roots.foldl (fun (x : Float) z => min x (z.1 - z.2.abs)) 1e300
      let b := roots.foldl (fun (x : Float) z => max x (z.1 + z.2.abs)) (-1e300)
      let next := max least (h * (b - a) * 0.625)
      if !(next < h * 0.078125) then break
      m := m + h * (a + b) / 2
      h := next
      roots := about m h
    for z in roots do
      if z.2 ≥ -1e-18 || h * z.2.abs < near * wide then found := found.push ⟨m + h * z.1, h * z.2.abs, false⟩
  | .ring .. =>
    -- On `z = cos + i sin` it is a polynomial over a power of `z`.
    let n := 2 * deg + 1
    let vals := (Array.range n).map fun i => f (g.at_ (tau * i.real / n.real))
    let coef := (Array.range n).map fun k' => Id.run do
      let k := k'.real - deg.real
      let mut s : Cx := (0, 0)
      for i in [0:n] do
        let t := tau * i.real * k / n.real
        s := Cx.add s (vals[i]! * t.cos, -(vals[i]! * t.sin))
      return s
    for z in allRoots coef do
      let r := Cx.abs z
      -- (One of each pair of a root and what it is across the circle.)
      if r > 0 && (r ≥ 1 || 1 - r < near) then
        let t := Float.atan2 z.2 z.1
        found := found.push ⟨if t < 0 then t + tau else t, r.log.abs, false⟩
  -- Twins: two real ones, or a pair, so near that which of the two it is is not told.
  let l := found.qsort fun a b => a.v < b.v
  let mut out : Array Hit := #[]
  for x in l do
    match out.back? with
    | some y =>
      if x.off < near && y.off < near && (x.v - y.v).abs < 4 * near then
        out := out.set! (out.size - 1) ⟨(x.v + y.v) / 2, 0, true⟩
      else out := out.push x
    | none => out := out.push x
  return out

/-- The fibres of a surface for `u` from one number to another, and whether they go round. -/
structure Chart where
  fibre : Float → Fibre
  lo : Float
  hi : Float
deriving Inhabited

/-- Two ways square to one and to each other, all of length one. -/
def frameF (a : F3) : F3 × F3 :=
  let x := V3.cross a ⟨1, 0, 0⟩
  let y := V3.cross a ⟨0, 1, 0⟩
  let e := F3.unit (if F3.len x ≥ F3.len y then x else y)
  (e, V3.cross a e)

def Surf.sheet (s : Surf) (b : Box) : Chart :=
  let lo : F3 := ⟨Rat.float b.lo.1, Rat.float b.lo.2.1, Rat.float b.lo.2.2⟩
  let hi : F3 := ⟨Rat.float b.hi.1, Rat.float b.hi.2.1, Rat.float b.hi.2.2⟩
  let m := (lo + hi).smul 0.5
  let h := F3.len (hi - lo) * 0.5 * 1.01 + 1e-3
  let line := fun (p v : F3) => let t := (m - p).dot v; Fibre.line p v (t - h) (t + h)
  -- (Where the turn starts is no place in particular.)
  let off := 0.7390851
  match s with
  | .cyl c a r2 =>
    let a := F3.unit (P3.float a); let (e, f) := frameF a; let c := P3.float c; let r := (Surd.float r2).sqrt
    ⟨fun u => line (c + e.smul (r * (u + off).cos) + f.smul (r * (u + off).sin)) a, 0, tau⟩
  | .tube c u w =>
    let c := P3.float c; let e := P3.float u; let f := P3.float w; let a := F3.unit (e.cross f)
    ⟨fun t => line (c + e.smul (t + off).cos + f.smul (t + off).sin) a, 0, tau⟩
  | .cone c a k2 =>
    let a := F3.unit (P3.float a); let (e, f) := frameF a; let c := P3.float c; let k := (Surd.float k2).sqrt
    ⟨fun u =>
      let v := F3.unit (a + e.smul (k * (u + off).cos) + f.smul (k * (u + off).sin))
      match line c v with
      | .line p v lo hi => .line p v (max lo 0) (max hi 1e-6)
      | g => g, 0, tau⟩
  | .torus c a R r =>
    let a := F3.unit (P3.float a); let (e, f) := frameF a; let c := P3.float c
    let R := Surd.float R; let r := Surd.float r
    let ring := fun u => let k := R + r * u.cos; Fibre.ring (c + a.smul (r * u.sin)) (e.smul k) (f.smul k)
    if R > r then ⟨fun u => ring (u + off), 0, tau⟩
    else let stop := (max (-1) (min 1 (-(R / r)))).acos; ⟨ring, -stop, stop⟩
  | .quad c a p q s =>
    let len := F3.len (P3.float a); let a := P3.float a; let (e, f) := frameF (F3.unit a); let c := P3.float c
    let p := Surd.float p; let q := Surd.float q; let s := Surd.float s
    let h := h / len
    let at_ := (m - c).dot a / (len * len)
    let ring := fun u => let k := (max 0 (p + q * u + s * u * u)).sqrt; Fibre.ring (c + a.smul u) (e.smul k) (f.smul k)
    -- (Only where there is any of it; the ends of a spheroid are drawn together, as a ball's.)
    let disc := q * q - 4 * p * s
    if s < 0 && disc > 0 then
      let o := -(q / (2 * s)); let k := disc.sqrt / (2 * s.abs)
      ⟨fun t => ring (o + k * t.sin), -tau / 4, tau / 4⟩
    else ⟨ring, at_ - h, at_ + h⟩
  | .sphere c r2 =>
    let a := F3.unit ⟨0.3127, 0.4519, 0.8351⟩; let (e, f) := frameF a; let c := P3.float c; let r := (Surd.float r2).sqrt
    ⟨fun u => .ring (c + a.smul (r * u.sin)) (e.smul (r * u.cos)) (f.smul (r * u.cos)), -tau / 4, tau / 4⟩
  | .egg c u v w =>
    -- (A ball's, stretched.)
    let a := F3.unit ⟨0.3127, 0.4519, 0.8351⟩; let (e, f) := frameF a
    let (x, y, z) := (P3.float u, P3.float v, P3.float w)
    let way := fun (p : F3) => x.smul p.x + y.smul p.y + z.smul p.z
    ⟨fun t => .ring (P3.float c + (way a).smul t.sin) ((way e).smul t.cos) ((way f).smul t.cos), -tau / 4, tau / 4⟩
  | .saddle c u v w =>
    let (c, u, v, w) := (P3.float c, P3.float u, P3.float v, P3.float w)
    let at_ := (m - c).dot u / u.dot u; let k := h / F3.len u
    ⟨fun t => line (c + u.smul t) (F3.unit (v + w.smul t)), at_ - k, at_ + k⟩
  | .plane n d =>
    let n' := P3.float n; let l := F3.len n'; let n' := n'.smul (1 / l); let d := Surd.float d / l
    let (e, f) := frameF n'
    let v := F3.unit (e.smul 0.8191 + f.smul 0.5736); let w := n'.cross v
    let o := m - n'.smul (m.dot n' - d)
    ⟨fun u => line (o + w.smul u) v, -h, h⟩

def Surf.degree : Surf → Nat
  | .plane .. => 1 | .torus .. => 4 | _ => 2

/-! ### The arcs -/

/-- An arc two surfaces share: its points at `0, 1, …, n`, with the way it goes there for each
step of one. Between them it is the cubic through both. -/
structure Arc where
  a : Surf
  b : Surf
  knots : List (P3 × P3)
deriving BEq, DecidableEq, Repr, Inhabited

/-- How the real roots stand on a fibre: how many, each alone or twins. -/
def signature (l : Array Hit) : List Bool := l.toList.map (·.twin)

def real (near : Float) (g : Fibre) (l : Array Hit) : Array Hit :=
  l.filter fun x => x.off < near && match g with | .line _ _ lo hi => lo ≤ x.v && x.v ≤ hi | _ => true

/-- How near two roots are to running together: a pair to being real, or two real ones to each
other. -/
def strain (g : Fibre) (l : Array Hit) : Float := Id.run do
  let mut m := 1e9
  for x in l do
    if !x.twin && x.off > 0 then m := min m (x.off + (if x.off < 1e-7 then 1e9 else 0))
  let r := l.filter (·.off < 1e-7)
  for i in [1:r.size] do m := min m (r[i]!.v - r[i - 1]!.v)
  match g with
  | .ring .. => if r.size > 1 then m := min m (r[0]!.v + tau - r.back!.v)
  | _ => pure ()
  return m

/-- The least of a function between two numbers that has one low place there. -/
def lowest (f : Float → Float) (a b : Float) : Float := Id.run do
  let k := 0.6180339887498949
  let mut a := a; let mut b := b
  let mut x := b - k * (b - a); let mut y := a + k * (b - a)
  let mut fx := f x; let mut fy := f y
  for _ in [0:60] do
    if fx < fy then b := y; y := x; fy := fx; x := b - k * (b - a); fx := f x
    else a := x; x := y; fx := fy; y := a + k * (b - a); fy := f y
  return (a + b) / 2

/-- The ways of a smooth row of points at `0, 1, …`, each from the five about it. -/
def slopes (p : Array F3) : Array F3 :=
  let n := p.size
  (Array.range n).map fun i =>
    if n < 5 then (p[min (n - 1) (i + 1)]! - p[i - 1]!).smul (1 / (min (n - 1) (i + 1) - (i - 1)).real)
    else
      let i0 := min (i - 2) (n - 5)
      let w : List Float := match i - i0 with
        | 0 => [-25, 48, -36, 16, -3]
        | 1 => [-3, -10, 18, -6, 1]
        | 2 => [1, -8, 0, 8, -1]
        | 3 => [-1, 6, -18, 10, 3]
        | _ => [3, -16, 36, -48, 25]
      (w.zipIdx.foldl (fun (acc : F3) (k, j) => acc + (p[i0 + j]!).smul k) ⟨0, 0, 0⟩).smul (1 / 12)

def cubic (p v q w : F3) (t : Float) : F3 :=
  let t2 := t * t; let t3 := t2 * t
  p.smul (2 * t3 - 3 * t2 + 1) + v.smul (t3 - 2 * t2 + t) + q.smul (3 * t2 - 2 * t3) + w.smul (t3 - t2)

/-- The arcs two surfaces share in a box, of the first one's fibres. Any may go on out of it. -/
def arcsOf (s t : Surf) (b : Box) : List Arc := Id.run do
  let sheet := s.sheet b
  let deg := t.degree
  let (own, other) := (s.held, t.held)
  let f := fun (p : F3) => other.at_ p
  let near := 1e-7
  let all : Float → Fibre × Array Hit := fun u => let g := sheet.fibre u; (g, g.hits f deg near)
  let sig : Float → List Bool := fun u => let (g, l) := all u; signature (real near g l)
  let tight : Float → Float := fun u => let (g, l) := all u; strain g l
  let n := 360
  let us := (Array.range (n + 1)).map fun i => sheet.lo + (sheet.hi - sheet.lo) * i.real / n.real
  let mut stops : Array Float := #[]
  -- Where two roots come nearest: there they may touch between two looks.
  let ts := us.map tight
  for i in [1:n] do
    if ts[i]! ≤ ts[i - 1]! && ts[i]! ≤ ts[i + 1]! && ts[i]! < 0.5 then
      let u := lowest tight us[i - 1]! us[i + 1]!
      stops := stops.push u
  let wide := sheet.hi - sheet.lo
  -- (Where they do touch, what is beside it may be a loop of any size: nearer and nearer by it on both sides.)
  let beside := (stops.filter fun u => tight u < 1e-4 || (sig u).any id).flatMap fun u => (Array.range 20).flatMap fun k =>
    let d := wide / n.real * (0.4 : Float).pow (k + 1).real
    #[u - d, u + d]
  let marks := ((us ++ stops ++ beside.filter fun u => sheet.lo < u && u < sheet.hi).qsort (· < ·))
  let mut cuts : Array Float := #[sheet.lo]
  -- (A near miss parts the arcs too, so that each has its points thick there.)
  for u in stops do if tight u < 0.05 || (sig (u - 1e-9 * wide)) != sig u then cuts := cuts.push u
  for i in [1:marks.size] do
    -- Where the roots change: halved, and again in what is left.
    let mut todo : List (Float × Float) := [(marks[i - 1]!, marks[i]!)]
    for _ in [0:400] do
      match todo with
      | [] => break
      | (a, b) :: rest =>
        todo := rest
        if sig a != sig b then
          if b - a ≤ 1e-15 * wide then cuts := cuts.push ((a + b) / 2)
          else
            let m := (a + b) / 2
            if m ≤ a || m ≥ b then cuts := cuts.push m else todo := (a, m) :: (m, b) :: todo
  let sorted := (cuts.push sheet.hi).qsort (· < ·)
  let mut ends : Array Float := #[]
  for u in sorted do
    match ends.back? with
    | some w =>
      -- (Two roots that pass each other run together a little before and after: they do at one place, the middle.)
      if u - w < 1e-5 * wide && (sig ((u + w) / 2)).any id then ends := ends.set! (ends.size - 1) ((u + w) / 2)
      else if u - w > 1e-9 * wide then ends := ends.push u
    | none => ends := ends.push u
  let mut out : List Arc := []
  for i in [1:ends.size] do
    let a := ends[i - 1]!; let b := ends[i]!
    let (g, l) := all ((a + b) / 2)
    let count := (real near g l).size
    for k in [0:count] do
      let sample := fun (m : Nat) => Id.run do
        let mut pts : Array F3 := #[]
        -- From the middle out, each root the nearest to where the last three point: by their parabola, as the places come
        -- nearer by squares toward an end, where by a line the next would be past it, on the other root that runs in there.
        let v0 := (real near g l)[k]!.v
        let place := fun (j : Nat) => (a + b) / 2 - (b - a) / 2 * (3.141592653589793 * j.real / m.real).cos
        let far : Float → Float → Float := fun x y => match g with
          | .ring .. => let d := (x - y).abs; let d := d - tau * (d / tau).floor; min d (tau - d)
          | _ => (x - y).abs
        let unwrap : Float → Float → Float := fun x y => match g with
          | .ring .. => x - tau * ((x - y) / tau).round
          | _ => x
        let walk := fun (js : List Nat) => Id.run do
          let mut row : Array F3 := #[]
          let mut last := v0; let mut before := v0; let mut third := v0; let mut known := 0
          for j in js do
            let (g', l') := all (place j)
            let guess := if known = 0 then last else if known = 1 then 2 * last - before else 3 * (last - before) + third
            let edge := j = 0 || j = m
            let pool := l'.filter fun x => x.off < (if edge then 1e-3 else 1e-5)
            let pool := if pool.isEmpty then l' else pool
            let mut best := pool[0]!
            for x in pool do if far x.v guess < far best.v guess then best := x
            third := before; before := last; last := unwrap best.v last; known := known + 1
            if edge then
              -- (Two that run together there are one place.)
              let twins := pool.filter fun x => far x.v last < 3e-6
              last := twins.foldl (fun acc x => acc + (unwrap x.v last - last)) 0 / twins.size.real + last
            row := row.push (g'.at_ last)
          return row
        let h := m / 2
        let up := walk ((List.range (m - h)).map (· + h + 1))
        let down := walk ((List.range h).reverse)
        pts := down.reverse ++ #[(sheet.fibre ((a + b) / 2)).at_ v0] ++ up
        return pts
      let mut m := 16
      let mut pts := sample m
      for _ in [0:6] do
        -- Twice as many, until the cubics keep to both surfaces between them.
        let w := slopes pts
        let mut bad := 0.0
        for j in [0:m] do
          let p := cubic pts[j]! w[j]! pts[j + 1]! w[j + 1]! 0.5
          bad := max bad (max (own.away p).abs (other.away p).abs)
        if bad < 2e-9 then break
        m := 2 * m; pts := sample m
      let w := slopes pts
      out := ⟨s, t, (pts.zip w).toList.map fun (p, v) => (p.exact, v.exact)⟩ :: out
  return out

/-- Which of two surfaces is followed by its own lines or circles: one the other meets in few
places, and with no end or tip of its own where that can be. -/
def Surf.rank : Surf → Nat
  | .cyl .. => 0 | .tube .. => 0 | .torus .. => 2 | .quad .. => 3 | .cone .. => 1 | .sphere .. => 4 | .plane .. => 5 | .egg .. => 4 | .saddle .. => 6

def traced (s t : Surf) (b : Box) : List Arc :=
  let first : Bool := match s, t with
    | .cyl _ _ r, .cyl _ _ r' => decide ((r' - r).sign ≥ 0)
    | _, _ => decide (s.rank ≤ t.rank)
  if first then arcsOf s t b else arcsOf t s b

namespace Arc
def size (g : Arc) : Nat := g.knots.length - 1

/-- Between two knots, so far on from the first, and the way it goes there. -/
def amid (a b : F3 × F3) (t : Float) : F3 × F3 :=
  let (p, v) := a; let (q, w) := b
  (cubic p v q w t,
    p.smul (6 * t * t - 6 * t) + v.smul (3 * t * t - 4 * t + 1) + q.smul (6 * t - 6 * t * t) + w.smul (3 * t * t - 2 * t))

/-- The arc at a number from 0 to `size`, and the way it goes there. -/
def at_ (g : Arc) (s : Float) : F3 × F3 :=
  let i := min (g.size - 1) s.floor.toUInt64.toNat
  match g.knots.drop i with
  | (p, v) :: (q, w) :: _ => amid (P3.float p, P3.float v) (P3.float q, P3.float w) (s - i.real)
  | (p, v) :: _ => (P3.float p, P3.float v)
  | [] => (⟨0, 0, 0⟩, ⟨0, 0, 0⟩)

/-- Its knots as floats: for many places of it, or many surfaces it may meet, worked out once. -/
def floats (g : Arc) : Array (F3 × F3) := (g.knots.map fun (p, v) => (P3.float p, P3.float v)).toArray

/-- The place on both surfaces in the plane through one across a way, from one near there: that one itself, where the two
lead off from it, as by a place they touch at. -/
def settle (a b : Held) (start m w : F3) (near : Float) : F3 := Id.run do
  let mut x := start; let mut was := 1e300
  for _ in [0:16] do
    let n := a.grad x; let k := b.grad x
    let d := ((k.cross w).smul (-(a.at_ x)) + (w.cross n).smul (-(b.at_ x)) + (n.cross k).smul ((m - x).dot w)).smul (1 / n.dot (k.cross w))
    let off := F3.len d
    if !(F3.len (x + d - start) < near) then return start
    -- (As near as it comes.)
    if off ≥ was * 0.5 then return x
    x := x + d; was := off
  return x

/-- Between two numbers, so far on from the first, the place that is on both surfaces, in the plane there across the line
from end to end: the cubics' own, settled. -/
def on (g : Arc) (a b t : Float) : F3 := Id.run do
  let (p, v) := g.at_ a; let (q, w) := g.at_ b; let near := 1e-5 * F3.len (q - p)
  let (one, two) := (g.a.held, g.b.held)
  let p := settle one two p p (F3.unit v) near; let q := settle one two q q (F3.unit w) near
  if t == 0 then return p
  if t == 1 then return q
  let w := F3.unit (q - p); let m := p + (q - p).smul t
  let mut s := a + (b - a) * t
  for _ in [0:8] do
    let (x, v) := g.at_ s
    s := max a (min b (s + (m - x).dot w / v.dot w))
  return settle one two (g.at_ s).1 m w near

/-- The part of it from one number to another, as points and ways of its own. -/
def part (g : Arc) (a b : Float) : List (F3 × F3) :=
  let inner := (List.range (g.size + 1)).filter fun i => i.real > a + 1e-6 && i.real < b - 1e-6
  let at_ := a :: inner.map Nat.real ++ [b]
  -- (Each with the steps before and after it, as they are of different lengths at the ends.)
  at_.map g.at_

/-- Where it meets a surface, not counting its own ends: none where it lies on it. -/
def meets (g : Arc) (s : Surf) (knots : Array (F3 × F3) := g.floats) : Option (List Float) := Id.run do
  let held := s.held
  let at_ := fun (x : Float) =>
    let i := min (knots.size - 2) x.floor.toUInt64.toNat
    (amid knots[i]! knots[i + 1]! (x - i.real)).1
  let pts := knots.map (·.1)
  let ds := pts.map held.away
  if ds.all fun d => d.abs < 3e-8 then return none
  let f := fun (x : Float) => held.away (at_ x)
  let mut out : List Float := []
  let n := g.size
  -- (What is on it all the way from an end is that end's: it sets out along it.)
  let on := fun (d : Float) => d.abs < 3e-9
  for i in [(ds.takeWhile on).size:n - (ds.reverse.takeWhile on).size] do
    let a := ds[i]!; let b := ds[i + 1]!
    if i > 0 && a.abs < 3e-9 then out := i.real :: out
    else if (a < 0 && b > 0) || (a > 0 && b < 0) then
      let mut lo := i.real; let mut hi := lo + 1
      for _ in [0:60] do
        let m := (lo + hi) / 2
        if (f m < 0) = (a < 0) then lo := m else hi := m
      out := (lo + hi) / 2 :: out
    -- A touch.
    if i > 0 && a.abs ≤ b.abs && a.abs ≤ ds[i - 1]!.abs && a.abs < 1e-3 then
      let x := lowest (fun x => (f x).abs) (i.real - 1) (i.real + 1)
      if (f x).abs < 1e-8 then out := x :: out
  -- (None at its ends, nor two in one place.)
  let p0 := pts[0]!; let p1 := pts.back!
  let l := (out.toArray.qsort (· < ·)).toList.filter fun x => let p := at_ x; F3.len (p - p0) > 1e-6 && F3.len (p - p1) > 1e-6
  return some (l.foldr (fun x acc => match acc with
    | y :: _ => if F3.len (at_ x - at_ y) < 1e-6 then acc else x :: acc
    | [] => [x]) [])

def box (g : Arc) : Box :=
  let l := g.knots.map fun (p, _) => Box.point p
  (match l with | b :: rest => rest.foldl Box.join b | [] => ⟨(0, 0, 0), (0, 0, 0)⟩).grow (1 / 1000)
end Arc

end LeanKernel
