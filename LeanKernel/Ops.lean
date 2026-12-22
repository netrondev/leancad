import LeanKernel.Measure

/-!
# Operations

In this file we define the operations a user of the kernel builds solids with.

## Main definitions

* `degrees`: an angle in degrees as its cosine and sine, exact where possible.
* `Solid.block`, `Solid.ball`, `Solid.cylinder`, `Solid.frustum`, `Solid.ring`: primitive solids.
* `Solid.extrude`, `Solid.revolve`: solids from outlines of straight edges.
* `Solid.extrudePath`, `Solid.revolvePath`: solids from outlines with arcs and rational parabolas.
* `Solid.solidly`: whether some four of some points are not coplanar.
* `Solid.hull`: the convex hull of some points.
* `Solid.sharply`, `Solid.shell`: offsets and shells.
* `Solid.chamferAll`: the chamfers of a convex polyhedral solid.

## Tags

extrude, revolve, offset, shell, chamfer, fillet, convex hull, arc, conic
-/

namespace LeanKernel

instance : OfScientific Surd := ⟨fun m s e => Surd.ofRat (OfScientific.ofScientific m s e)⟩

def ratio (a b : Int) : Surd := Surd.ofRat ((a : Rat) / (b : Rat))
/-- `root n` is the square root of the natural number `n`. -/
def root (n : Nat) : Surd := Surd.sqrtRat n

/-- `sqrt q` is the square root of the non-negative rational `q`. -/
def sqrt (q : Rat) : Surd := Surd.sqrtRat q

/-- `sinCos x` is the pair of Taylor series `x - x³/3! + x⁵/5! …` and `1 - x²/2! + …`, as rationals to 40
decimal places, for `x` up to 4. -/
def sinCos (x : Rat) : Rat × Rat :=
  let cut := fun (q : Rat) => mkRat (q * (10 ^ 40 : Nat)).floor (10 ^ 40)
  let rec go : Nat → Nat → Rat → Rat × Rat → Rat × Rat
    | 0, _, _, acc => acc
    | n + 1, k, t, (s, c) =>
      let t' := cut (t * x / (k + 1 : Nat))
      let acc := match k % 4 with
        | 0 => (s, c + t) | 1 => (s + t, c) | 2 => (s, c - t) | _ => (s - t, c)
      go n (k + 1) t' acc
  go 60 0 1 (0, 0)

/-- `rooted a` is the cosine and sine of the angle `a`, from 0 to 90°, where they can be written with square roots.
Such angles are the whole multiples of 3°, which are multiples of 30° and 45° minus a multiple of 36°, and halves of
such angles. -/
def rooted (a : Rat) : Option (Surd × Surd) :=
  let turned := fun (x y : Surd × Surd) => (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)
  let times := fun (n : Nat) (x : Surd × Surd) => n.repeat (turned x) (1, 0)
  let h : Surd := Surd.ofRat (1 / 2)
  let rec go : Nat → Rat → Option (Surd × Surd)
    | 0, a => do
      let a := a.num.toNat
      let k ← (List.range 5).find? fun k => (a + 36 * k) % 15 = 0
      let b := a + 36 * k
      let (i, j) := if b % 30 = 0 then (b / 30, 0) else ((b + 360 - 45) / 30, 1)
      let fifth := ((1 + root 5) * h * h, -(← (10 - 2 * root 5).root?) * h * h)
      return turned (turned (times i (root 3 * h, h)) (times j (root 2 * h, root 2 * h))) (times k fifth)
    | n + 1, a => do
      let (c, _) ← go n (2 * a)
      return (← ((1 + c) * h).root?, ← ((1 - c) * h).root?)
  let halves := a.den.log2
  if a.den = 2 ^ halves then go halves a else none

/-- `degrees a` is the angle `a`, in degrees, as its cosine and sine. They are exact where they can be written with
square roots. Any other angle is known only by its decimals, so it becomes the simplest rotation with rational cosine
and sine within 10⁻¹⁶ of them. The angle of a slope or of an integer triangle, such as $\arccos(4/5)$, then comes out
exact. -/
def degrees (a : Rat) : Surd × Surd :=
  let quarters := (a / 90).floor
  let rest := a - 90 * quarters
  let (c, s) : Surd × Surd :=
    (rooted rest).getD <|
      let pi := (Iv.pi.lo + Iv.pi.hi) / 2
      let (s, c) := sinCos (pi * rest / 360)
      let (t, off) := (s / c, mkRat 1 (10 ^ 16))
      let t := if t ≤ off then t else simplest 60 (t - off) (t + off)
      (Surd.ofRat ((1 - t * t) / (1 + t * t)), Surd.ofRat (2 * t / (1 + t * t)))
  match quarters % 4 with
  | 0 => (c, s) | 1 => (-s, c) | 2 => (-c, -s) | _ => (s, -c)

/-- `acosDeg c` is the angle, in degrees, whose cosine is `c`, to about thirty places. The cosine `c` lies between -1
and 1. Applied to this angle, `degrees` gives the cosine back exactly if the sine is rational too. -/
def acosDeg (c : Rat) : Rat :=
  let x := (List.range 8).foldl (init := (3 / 2 : Rat)) fun x _ =>
    let (s, d) := sinCos x; let y := x + (d - c) / s; mkRat (y * (10 ^ 40 : Nat)).floor (10 ^ 40)
  x * 360 / (Iv.pi.lo + Iv.pi.hi)

def tanDeg (a : Rat) : Surd := let (c, s) := degrees a; s / c

def up (x : Surd) : Rat := (Iv.ofSurd x).hi

namespace Solid

/-- `halfSpace n d` is the half-space of points with `n · x ≤ d`. -/
def halfSpace (n : P3) (d : Surd) : Solid := prim [(.plane n d, false)] none

/-- `block lo hi` is the block between the opposite corners `lo` and `hi`. -/
def block (lo hi : P3) : Solid :=
  prim [(.plane (vec 1 0 0) hi.x, false), (.plane (vec 0 1 0) hi.y, false), (.plane (vec 0 0 1) hi.z, false),
    (.plane (vec (-1) 0 0) (-lo.x), false), (.plane (vec 0 (-1) 0) (-lo.y), false),
    (.plane (vec 0 0 (-1)) (-lo.z), false)] (some ((Box.point lo).join (Box.point hi)))

/-- `tubeBox p q a r` is a bounding box of the discs of radius `r` perpendicular to `a`, from `p` to `q`. -/
def tubeBox (p q a : P3) (r : Surd) : Box :=
  let b := (Box.point p).join (Box.point q)
  -- The fraction of `a` that is not along the coordinate axis is a sum of two squares over a sum of three.
  let reach := fun (x : Surd) => Iv.up (up r * (Iv.sqrtOfSquare (.ofSurd (1 - x * x / a.dot a))).hi)
  -- The box has no extent along an axis the discs are perpendicular to, so that flush ends stay flush.
  let reach := fun (x : Surd) => if (1 - x * x / a.dot a).isZero then 0 else reach x
  let (x, y, z) := (reach a.x, reach a.y, reach a.z)
  ⟨(b.lo.1 - x, b.lo.2.1 - y, b.lo.2.2 - z), (b.hi.1 + x, b.hi.2.1 + y, b.hi.2.2 + z)⟩

def ball (c : P3) (r : Surd) : Solid :=
  if r.sign ≤ 0 then refused "a ball with no radius" else
  prim [(.sphere c (r * r), false)] (some ((Box.point c).grow (up r)))

/-- `cylinder p q r` is the cylinder of radius `r` from `p` to `q`. -/
def cylinder (p q : P3) (r : Surd) : Solid :=
  let a := q - p
  if r.sign ≤ 0 || a.isZero then refused "a cylinder with no radius or no length" else
  prim [(.cyl p a (r * r), false), (.plane a (a.dot q), false), (.plane (-a) (-(a.dot p)), false)]
    (some (tubeBox p q a r))

/-- `frustum p q r s` is the truncated cone from `p`, with radius `r`, to `q`, with radius `s`. -/
def frustum (p q : P3) (r s : Surd) : Solid :=
  if r == s then cylinder p q r else
  let (p, q, r, s) := if r.lt s then (q, p, s, r) else (p, q, r, s)
  if s.sign < 0 || (q - p).isZero then refused "a cone with a radius below nothing, or no length" else
  let a := q - p
  let tip := p + a.smul (r / (r - s))
  prim [(.cone tip (-a) ((r - s) * (r - s) / a.dot a), false), (.plane a (a.dot q), false),
    (.plane (-a) (-(a.dot p)), false)]
    (some (tubeBox p q a r))

def ring (c a : P3) (R r : Surd) : Solid :=
  if r.sign ≤ 0 || R.isZero || a.isZero then refused "a ring with no radius or no axis" else
  -- With its centre circle past the axis, a lemon reaches furthest at its tips, on the axis.
  let reach := if R.sign < 0 then (Iv.sqrtOfSquare (.ofSurd (r * r - R * R))).hi else up (R + r)
  prim [(.torus c a R r, false)] (some ((Box.point c).grow reach))

/-- `quadric p q s lo hi` is the set of points with `ρ² ≤ p + q z + s z²` about the z axis, between the heights
`lo` and `hi`. -/
def quadric (p q s lo hi : Surd) : Solid :=
  let rho2 := fun (z : Surd) => (Iv.ofSurd (p + q * z + s * z * z)).hi
  -- The solid is widest at an end or, where it narrows towards both ends, in the middle.
  let mid := if s.sign < 0 then rho2 (-(q / (2 * s))) else 0
  -- Where `ρ²` would be negative there are no points, and nothing to bound.
  let r := Iv.sqrtHi (max 0 (max mid (max (rho2 lo) (rho2 hi))))
  let z := (Box.point (vec 0 0 lo)).join (Box.point (vec 0 0 hi))
  prim [(.quad (vec 0 0 0) (vec 0 0 1) p q s, false), (.plane (vec 0 0 1) hi, false), (.plane (vec 0 0 (-1)) (-lo), false)]
    (some ⟨(-r, -r, z.lo.2.2), (r, r, z.hi.2.2)⟩)

/-- `ellipticCylinder a b lo hi` is the ellipse with semi-axes `a` along x and `b` along y, extruded from `lo` up to
`hi`. -/
def ellipticCylinder (a b lo hi : Surd) : Solid :=
  prim [(.tube (vec 0 0 0) (vec a 0 0) (vec 0 b 0), false), (.plane (vec 0 0 1) hi, false), (.plane (vec 0 0 (-1)) (-lo), false)]
    (some ((Box.point (vec a b lo)).join (Box.point (vec (-a) (-b) hi))))

def unions : List Solid → Solid
  | [] => prim [(.plane (vec 0 0 1) 0, false), (.plane (vec 0 0 (-1)) (-1), false)] none
  | [a] => a
  | a :: rest => a ∪ unions rest

def cuts (a : Solid) (l : List Solid) : Solid := l.foldl (· \ ·) a

/-! ### Flat outlines -/

abbrev P2 := Surd × Surd

/-- `parabolic a b c` is the region inside the parabola that leaves `a` towards `b` and comes from `b` to `c`,
extruded upward. It continues past both ends. -/
def parabolic (a b c : P2) : Solid :=
  let of := fun (p : P2) => vec p.1 p.2 0
  let (a, b, c) := (of a, of b, of c)
  let (u, w) := ((b - a).smul 2, a - b.smul 2 + c)
  prim [(.trough a u w, false)] none

/-- `left a b c` is the sign of twice the signed area of `a b c`, positive with `c` to the left of `a b`. -/
def left (a b c : P2) : Int := ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)).sign

def sides {α : Type} (l : List α) : List (α × α) := l.zip (l.drop 1 ++ l.take 1)

/-- `earParts fuel l` splits the counter-clockwise outline `l` into convex parts, one ear at a time. -/
def earParts : Nat → List P2 → List (List P2)
  | 0, _ => []
  | fuel + 1, l =>
    if l.length < 3 then []
    else if (sides l).all fun (a, b) => l.all fun c => left a b c ≥ 0 then [l]
    else
      let turned := (List.range l.length).map fun k => l.drop k ++ l.take k
      let ear := turned.findSome? fun
        | a :: b :: c :: rest =>
          if left a b c > 0 && rest.all fun p =>
            !(left a b p ≥ 0 && left b c p ≥ 0 && left c a p ≥ 0) then some ([a, b, c], a :: c :: rest) else none
        | _ => none
      match ear with
      | some (t, rest) => t :: earParts fuel rest
      | none => []

/-- `cutIn hubs l` splits the outline `l` in two at a reflex vertex, along one of that vertex's two edges extended
to the first edge it meets. We prefer a cut from or to a point of `hubs`, the centres of arcs, so that no cut extends
along a tangent of an arc. Next we prefer a cut that ends at a vertex, and then the shorter. -/
def cutIn (hubs l : List P2) : Option (List P2 × List P2) :=
  let turned := (List.range l.length).map fun k => l.drop k ++ l.take k
  let hit := fun (b d : P2) (rest : List P2) =>
    -- We find the nearest point `b + t d` on an edge from x to y, with the number of vertices before it.
    ((rest.zip (rest.drop 1)).zipIdx.filterMap fun ((x, y), i) =>
      let e := (y.1 - x.1, y.2 - x.2)
      let det := d.1 * e.2 - d.2 * e.1
      if det.isZero then none else
        let w := (x.1 - b.1, x.2 - b.2)
        let t := (w.1 * e.2 - w.2 * e.1) / det
        let s := (w.1 * d.2 - w.2 * d.1) / det
        if t.sign > 0 && s.sign ≥ 0 && (s - 1).sign ≤ 0 then
          some (t, i, if s.isZero then x else if (s - 1).isZero then y else (x.1 + e.1 * s, x.2 + e.2 * s))
        else none).foldl (fun (acc : Option (Surd × Nat × P2)) h => match acc with
          | some k => if (h.1 - k.1).sign < 0 then some h else acc
          | none => some h) none
  let tidy := fun (l : List P2) =>
    -- We keep no vertex twice, and none where the outline does not turn.
    let l := (sides l).filterMap fun (a, b) => if a == b then none else some a
    let n := l.length
    (((l.drop (n - 1) ++ l).zip (l.zip (l.drop 1 ++ l.take 1))).filter fun (a, b, c) => left a b c ≠ 0).map (·.2.1)
  let cuts := turned.flatMap fun
    | b :: rest => match rest.getLast?, rest.head? with
      | some a, some c =>
        if left a b c ≥ 0 then [] else
          [a, c].filterMap fun from_ =>
            let d := (b.1 - from_.1, b.2 - from_.2)
            (hit b d rest).map fun (t, i, h) =>
              ((if hubs.contains from_ || hubs.contains b then 2 else 0) + (if rest.contains h then 1 else 0), t * t * (d.1 * d.1 + d.2 * d.2), tidy (b :: rest.take (i + 1) ++ [h]), tidy (b :: h :: rest.drop (i + 1)))
      | _, _ => []
    | [] => []
  (cuts.foldl (fun (acc : Option (Nat × Surd × List P2 × List P2)) x => match acc with
    | some k => if x.1 > k.1 || (x.1 = k.1 && (x.2.1 - k.2.1).sign < 0) then some x else acc
    | none => some x) none).map (·.2.2)

/-- `slicedParts hubs fuel l` splits the counter-clockwise outline `l` into convex parts. Where the outline is
convex, it is the only part. Otherwise we cut along extensions of its own edges, so that the parts have no walls
other than the outline's. -/
def slicedParts (hubs : List P2) : Nat → List P2 → Option (List (List P2))
  | 0, _ => none
  | fuel + 1, l =>
    if l.length < 3 then some []
    else if (sides l).all fun (a, b) => l.all fun c => left a b c ≥ 0 then some [l]
    else do
      let (x, y) ← cutIn hubs l
      return (← slicedParts hubs fuel x) ++ (← slicedParts hubs fuel y)

def convexParts (fuel : Nat) (l : List P2) (hubs : List P2 := []) : List (List P2) :=
  (slicedParts hubs (2 * fuel) l).getD (earParts fuel l)

def ccw (l : List P2) : List P2 :=
  let twice := (sides l).foldl (fun acc (a, b) => acc + (a.1 * b.2 - a.2 * b.1)) (0 : Surd)
  if twice.sign < 0 then l.reverse else l

/-- `extrude outline lo hi` is the outline in the plane `z = lo`, extruded up to `z = hi`. -/
def extrude (outline : List P2) (lo hi : Surd) : Solid :=
  unions ((convexParts outline.length (ccw outline)).map fun part =>
    let walls := (sides part).map fun (a, b) =>
      let n := vec (b.2 - a.2) (a.1 - b.1) 0
      (Surf.plane n (n.dot (vec a.1 a.2 0)), false)
    let boxes := part.map fun p => (Box.point (vec p.1 p.2 lo)).join (Box.point (vec p.1 p.2 hi))
    prim (walls ++ [(.plane (vec 0 0 1) hi, false), (.plane (vec 0 0 (-1)) (-lo), false)])
      (match boxes with | b :: rest => some (rest.foldl Box.join b) | [] => none))

/-- `turnedSide a b` is the region left of the line from `a` to `b`, in points `(ρ, z)`, revolved about the z axis.
It is given as a surface and whether the region is outside it, and it is `none` where the line is the axis. -/
def turnedSide (a b : P2) : Option (Surf × Bool) :=
  let z := vec 0 0 1
  -- The region is `α ρ + β z ≤ γ`.
  let α := b.2 - a.2
  let β := a.1 - b.1
  let γ := α * a.1 + β * a.2
  if α.isZero then some (Surf.plane (vec 0 0 β) γ, false)
  else if β.isZero then
    -- Beyond the axis it constrains nothing.
    if a.1.sign ≤ 0 then none else some (Surf.cyl (vec 0 0 0) z (a.1 * a.1), α.sign < 0)
  else
    -- We compute its apex, and the direction in which `ρ = (γ - β z) / α` opens.
    let k := β / α
    some (Surf.cone (vec 0 0 (γ / β)) (vec 0 0 (-k)) (k * k), α.sign < 0)

def joinBoxes (l : List Box) : Option Box := match l with | b :: rest => some (rest.foldl Box.join b) | [] => none

/-- `revolve outline` is the outline of points `(ρ, z)`, `ρ ≥ 0`, revolved a full turn about the z axis. -/
def revolve (outline : List P2) : Solid :=
  unions ((convexParts outline.length (ccw outline)).map fun part =>
    prim ((sides part).filterMap fun (a, b) => turnedSide a b) (joinBoxes (part.map fun p =>
      (Box.point (vec p.1 p.1 p.2)).join (Box.point (vec (-p.1) (-p.1) p.2)))))

/-! ### Outlines with arcs -/

/-- A `Leg` is the next piece of an outline from the point it has reached. It is a straight line, an arc about a
centre, counter-clockwise or not, or a rational parabola with a control point between its ends. The square of that
control point's weight is `w2`, and the end weights are 1. -/
inductive Leg where
  | to (p : P2)
  | arc (centre : P2) (ccw : Bool) (p : P2)
  | bend (pole : P2) (w2 : Surd) (p : P2)

def Leg.stop : Leg → P2 | to p => p | arc _ _ p => p | bend _ _ p => p

/-- `Leg.conic a b p` is the leg of a rational parabola from `a` via the control point `b` to `p`, each with its
weight. It is a circular arc where the control point is equidistant from both ends and the weight is the cosine of
half the angle it turns through. -/
def Leg.conic : P2 × Surd → P2 × Surd → P2 × Surd → Res Leg
  | (a, wa), (b, wb), (p, wp) =>
    let dot := fun (x y : P2) => x.1 * y.1 + x.2 * y.2
    let u : P2 := (b.1 - a.1, b.2 - a.2)
    let v : P2 := (p.1 - b.1, p.2 - b.2)
    let d : P2 := (p.1 - a.1, p.2 - a.2)
    let turn := u.1 * v.2 - u.2 * v.1
    if !(wa.sign > 0 && wb.sign > 0 && wp.sign > 0) then throw "a pole's weight that is not above zero"
    else if turn.isZero && (dot u v).sign ≥ 0 then return .to p
    else if !turn.isZero && dot u u == dot v v && 4 * (wb * wb) * dot u u == wa * wp * dot d d then
      -- The centre lies on both lines perpendicular to the curve at its ends.
      let k := dot u d / turn
      return .arc (p.1 - v.2 * k, p.2 + v.1 * k) (turn.sign > 0) p
    else if turn.isZero then throw "a rational parabola that turns back on itself"
    else return .bend b (wb * wb / (wa * wp)) p

/-- `Leg.conics a l` is the list of legs of a spline of rational parabolas, with a control point between each two
ends. -/
def Leg.conics : P2 × Surd → List (P2 × Surd) → Res (List Leg)
  | _, [] => return []
  | _, [_] => throw "a spline of rational parabolas with a pole too few"
  | a, b :: p :: rest => return (← Leg.conic a b p) :: (← Leg.conics p rest)

/-- A `Cap` is the region between a curved leg and its chord `a b`, to the left of the chord, which is the part of a
conic there. The curve is either an arc about a centre, given with its radius squared, or tangent to the lines from a
control point, given with that point's weight squared. -/
structure Cap where
  conic : Conic
  a : P2
  b : P2
  by_ : (P2 × Surd) ⊕ (P2 × Surd)

/-- `c.clear e` is whether the edge `e` is clear of the cap `c`, that is, whether it lies entirely on the other side
of the chord or nowhere inside the conic. -/
def Cap.clear (c : Cap) : P2 × P2 → Bool
  | (p, q) =>
    let (x, y) := (left c.a c.b p, left c.a c.b q)
    -- At fraction `t` of the way along it, the conic's value is `f + k t + m t²`.
    let mid := ((p.1 + q.1) / 2, (p.2 + q.2) / 2)
    let (f, g, h) := (c.conic.at_ p.1 p.2, c.conic.at_ q.1 q.2, c.conic.at_ mid.1 mid.2)
    let m := 2 * (f + g - 2 * h)
    let k := g - f - m
    x ≤ 0 && y ≤ 0 && (x < 0 || y < 0) ||
      f.sign ≥ 0 && g.sign ≥ 0 && (k.sign ≥ 0 || (k + 2 * m).sign ≤ 0 || (4 * m * f - k * k).sign ≥ 0)

/-- `bent at_ a p b w2` is the surface tangent to the lines from `at_ p` to `at_ a` and `at_ b` at those points,
extruded perpendicular to them. Its cross-section is `Conic.blend`. -/
def bent (at_ : P2 → P3) (a p b : P2) (w2 : Surd) : Res Surf := do
  let half := Surd.ofRat (1 / 2)
  let (edge, mid, chord) := (at_ p, (at_ a + at_ b).smul half, (at_ b - at_ a).smul half)
  if w2 == 1 then return .trough ((edge + mid).smul half) chord ((mid - edge).smul half)
  if (1 - w2).sign < 0 then throw "a hyperbola drawn along a line is not done"
  let o := edge + (mid - edge).smul (1 - w2).inv
  let (u, w) ← squared (chord.smul (← rootOf "a conic's half axis" (1 - w2)).inv) ((edge - o).smul (← rootOf "a pole's weight" w2))
  return .tube o u w

/-- `cubicWall p0 p1 p2 p3 a inner` is the wall through the cubic with control points `p0`, `p1`, `p2` and `p3`,
extruded along `a`, together with whether the point `inner` is on the side the wall is defined from. Where the cubic
crosses itself, one part of it has the other side inside, and no single wall covers both. -/
def cubicWall (p0 p1 p2 p3 a inner : P3) : Res (Surf × Bool) := do
  let across := fun (d : P3) => d - a.smul (d.dot a / a.dot a)
  let u := across ((p1 - p0).smul 3)
  let v := across ((p0 - p1.smul 2 + p2).smul 3)
  let w := across (p3 - p2.smul 3 + p1.smul 3 - p0)
  let n := v.cross w
  if n == vec 0 0 0 then throw "a cubic that goes evenly some way, or is none"
  -- Measured from `s`, the coefficient of `t` points the same way as that of `t³`.
  let s := -((u.cross w).dot n / (2 * n.dot n))
  let way := u + v.smul (2 * s) + w.smul (3 * s * s)
  let b := way.dot w / w.dot w
  if b.sign < 0 then
    let r ← rootOf "where a cubic crosses itself" (-b)
    if [s - r, s + r].any fun t => t.sign > 0 && (t - 1).sign < 0 then throw "a cubic on past where its curve crosses itself"
  let wall := Surf.wall (p0 + u.smul s + v.smul (s * s) + w.smul (s * s * s)) (v + w.smul (3 * s)) w b
  match wall.side inner with
  | 0 => throw "a place on a wall that is to be to a side of it"
  | x => return (wall, x > 0)

/-- `turnedCubic p0 p1 p2 p3 c a inner` is the cubic with control points `(ρ, h)` revolved about the axis through `c`
along `a`, with `ρ` the distance from the axis and `h` the distance along it in multiples of `a`, together with whether
the point `inner` is on the side the surface is defined from. As for `cubicWall`, where the cubic crosses itself one
part of it has the other side inside. -/
def turnedCubic (p0 p1 p2 p3 : Surd × Surd) (c a inner : P3) : Res (Surf × Bool) := do
  let add := fun (x y : Surd × Surd) => (x.1 + y.1, x.2 + y.2)
  let times := fun (k : Surd) (x : Surd × Surd) => (k * x.1, k * x.2)
  let cross := fun (x y : Surd × Surd) => x.1 * y.2 - x.2 * y.1
  let u := times 3 (add p1 (times (-1) p0))
  let v := times 3 (add (add p0 (times (-2) p1)) p2)
  let w := add (add p3 (times (-3) p2)) (add (times 3 p1) (times (-1) p0))
  let n := cross v w
  if n.isZero then throw "a cubic that goes evenly some way, or is none"
  -- Measured from `s`, the coefficient of `t` points the same way as that of `t³`.
  let s := -(cross u w / (2 * n))
  let way := add (add u (times (2 * s) v)) (times (3 * s * s) w)
  let b := (way.1 * w.1 + way.2 * w.2) / (w.1 * w.1 + w.2 * w.2)
  if b.sign < 0 then
    let r ← rootOf "where a cubic crosses itself" (-b)
    if [s - r, s + r].any fun t => t.sign > 0 && (t - 1).sign < 0 then throw "a cubic on past where its curve crosses itself"
  let o := add (add p0 (times s u)) (add (times (s * s) v) (times (s * s * s) w))
  let surf := Surf.lathe c a o (add v (times (3 * s) w)) w b
  match surf.side inner with
  | 0 => throw "a place on a turned cubic that is to be to a side of it"
  | x => return (surf, x > 0)

/-- `odd fuel l` is the set of points inside an odd number of the solids `l`. -/
def odd : Nat → List Solid → Solid
  | 0, l => unions l
  | fuel + 1, l =>
    if l.length ≤ 1 then unions l else
      let a := odd fuel (l.take (l.length / 2)); let b := odd fuel (l.drop (l.length / 2))
      (a \ b) ∪ (b \ a)

/-- `within start legs flat round` is the solid over the region inside a closed outline, whose last leg runs back to
the start. The functions `flat` and `round` give what a convex planar part and an arc's cap each become.

Where every cap is clear of all the other edges, the edges bound a polygon, and each cap lies inside it or outside
it, to be cut or added. The polygon's orientation decides which. Otherwise nothing is determined about how they lie,
and nothing needs to be. A point is inside the outline if it is inside an odd number of the caps and of the triangles
from one vertex to each edge. -/
def within (start : P2) (legs : List Leg) (flat : List P2 → Solid) (round : Cap → Solid) : Solid :=
  let starts := start :: legs.map Leg.stop
  let corners := starts.foldr (fun p acc => if acc.head? == some p then acc else p :: acc) ([] : List P2)
  let corners := if corners.getLast? == some start && corners.length > 1 then corners.dropLast else corners
  -- Each edge of the polygon comes with its cap, and with the arc's turning direction if it is an arc's chord.
  let all := (starts.zip (legs ++ (if starts.getLast? == some start then [] else [Leg.to start]))).filterMap fun (a, l) => match l with
    | .to b => if a == b then none else some ((a, b), (none : Option (Bool × Cap)))
    | .arc c turn b =>
      let r2 := (a.1 - c.1) * (a.1 - c.1) + (a.2 - c.2) * (a.2 - c.2)
      let (s, t) := if turn then (b, a) else (a, b)
      some ((a, b), some (turn, ⟨⟨1, 0, 1, -2 * c.1, -2 * c.2, c.1 * c.1 + c.2 * c.2 - r2⟩, s, t, .inl (c, r2)⟩))
    | .bend p w2 b =>
      let turn := left a b p < 0
      let (s, t) := if turn then (b, a) else (a, b)
      some ((a, b), some (turn, ⟨Conic.blend s p t w2, s, t, .inr (p, w2)⟩))
  let caps := all.zipIdx.filterMap fun ((_, x), i) => x.map (i, ·)
  if caps.all fun (i, _, cap) => all.zipIdx.all fun ((side, _), j) => i == j || cap.clear side then
    let twice := (sides corners).foldl (fun acc (a, b) => acc + (a.1 * b.2 - a.2 * b.1)) (0 : Surd)
    let (added, cut) := caps.partition fun (_, turn, _) => turn == (twice.sign ≥ 0)
    cuts (unions ((convexParts corners.length (ccw corners)).map flat ++ added.map fun (_, _, cap) => round cap))
      (cut.map fun (_, _, cap) => round cap)
  else
    let fan := match corners with
      | hub :: rest => (rest.zip (rest.drop 1)).filterMap fun (a, b) => if left hub a b = 0 then none else some (ccw [hub, a, b])
      | [] => []
    let l := fan.map flat ++ caps.map fun (_, _, cap) => round cap
    odd l.length l

/-- `arcBox c r2 a b` is the bounding box, flat at `z = 0`, of the part of a disc left of its chord `a b`. -/
def arcBox (c : P2) (r2 : Surd) (a b : P2) : Box :=
  let r := (Iv.sqrtOfSquare (.ofSurd r2)).hi
  let at_ := fun (p : P2) => Box.point (vec p.1 p.2 0)
  let o := at_ c
  -- We take each of the four extreme points along the axes where it is, or may be, left of the chord.
  let far := [(1, 0), (0, 1), (-1, 0), (0, -1)].filterMap fun ((x, y) : Rat × Rat) =>
    let d := (b.1 - a.1, b.2 - a.2)
    let way := Surd.ofRat x * d.2 * (-1) + Surd.ofRat y * d.1
    let off := (c.2 - a.2) * d.1 - (c.1 - a.1) * d.2
    -- The point is left of the chord where `off + r way ≥ 0`.
    let neg := off.sign < 0 && (way.sign ≤ 0 || (way * way * r2 - off * off).sign < 0) ||
      off.sign = 0 && way.sign < 0 || off.sign > 0 && way.sign < 0 && (way * way * r2 - off * off).sign > 0
    if neg then none else
      some (⟨(o.lo.1 + x * r, o.lo.2.1 + y * r, 0), (o.hi.1 + x * r, o.hi.2.1 + y * r, 0)⟩ : Box)
  far.foldl Box.join ((at_ a).join (at_ b))

/-- `c.box` is the bounding box of the cap `c`. A cap tangent to the lines from a control point lies between them
and its chord. -/
def Cap.box (c : Cap) : Box := match c.by_ with
  | .inl (o, r2) => arcBox o r2 c.a c.b
  | .inr (p, _) => let at_ := fun (p : P2) => Box.point (vec p.1 p.2 0); ((at_ c.a).join (at_ c.b)).join (at_ p)

/-- `extrudePath start legs lo hi` is the outline extruded from `z = lo` to `z = hi`. -/
def extrudePath (start : P2) (legs : List Leg) (lo hi : Surd) : Solid :=
  let ends : List (Surf × Bool) := [(.plane (vec 0 0 1) hi, false), (.plane (vec 0 0 (-1)) (-lo), false)]
  let side := fun ((a, b) : P2 × P2) =>
    let n := vec (b.2 - a.2) (a.1 - b.1) 0
    (Surf.plane n (n.dot (vec a.1 a.2 0)), false)
  within start legs
    (fun part => prim ((sides part).map side ++ ends)
      (joinBoxes (part.map fun p => (Box.point (vec p.1 p.2 lo)).join (Box.point (vec p.1 p.2 hi)))))
    fun c =>
      let b' := c.box
      let z := (Box.point (vec 0 0 lo)).join (Box.point (vec 0 0 hi))
      let wall : Res Surf := match c.by_ with
        | .inl (o, r2) => .ok (Surf.cyl (vec o.1 o.2 0) (vec 0 0 1) r2)
        | .inr (p, w2) => bent (fun p => vec p.1 p.2 0) c.a p c.b w2
      match wall with
      | .ok s => prim ((s, false) :: (if c.a == c.b then [] else [side (c.a, c.b)]) ++ ends)
          (some ⟨(b'.lo.1, b'.lo.2.1, z.lo.2.2), (b'.hi.1, b'.hi.2.1, z.hi.2.2)⟩)
      | .error why => refused why

/-- `revolvePath start legs` is the outline of points `(ρ, z)`, `ρ ≥ 0`, revolved a full turn about the z axis. -/
def revolvePath (start : P2) (legs : List Leg) : Res Solid := do
  let s := within start legs
    (fun part => prim ((sides part).filterMap fun (a, b) => turnedSide a b)
      (joinBoxes (part.map fun p => (Box.point (vec p.1 p.1 p.2)).join (Box.point (vec (-p.1) (-p.1) p.2)))))
    fun c =>
      let b' := c.box
      let out := b'.hi.1
      let surf : Res Surf := match c.by_ with
        | .inl (o, r2) => if o.1.isZero then .ok (Surf.sphere (vec 0 0 o.2) r2) else
          (rootOf "an arc's radius" r2).map fun r => Surf.torus (vec 0 0 o.2) (vec 0 0 1) o.1 r
        | .inr _ => .ok (.turned (vec 0 0 0) (vec 0 0 1) c.conic)
      match surf with
      | .ok s => prim ((s, false) :: if c.a == c.b then [] else (turnedSide c.a c.b).toList) (some ⟨(-out, -out, b'.lo.2.1), (out, out, b'.hi.2.1)⟩)
      | .error why => refused why
  match s.no with
  | some why => throw why
  | none => return s

/-- `Leg.before c a ccw x y` holds when, going around `c` from `a` in the direction `ccw`, `x` comes before `y`. We
compare first the half turn each lies in, then the orientation of one relative to the other. -/
def Leg.before (c a : P2) (ccw : Bool) (x y : P2) : Bool :=
  let v := fun (p : P2) => ((p.1 - c.1, p.2 - c.2) : P2)
  let turn := fun (p q : P2) => (if ccw then 1 else -1) * ((v p).1 * (v q).2 - (v p).2 * (v q).1).sign
  let half := fun (p : P2) => let k := turn a p
    if k > 0 || k == 0 && ((v a).1 * (v p).1 + (v a).2 * (v p).2).sign > 0 then 0 else 1
  half x < half y || half x == half y && turn x y > 0

/-- `Leg.clipped start legs` is the part of a closed outline of lines and arcs where `ρ ≥ 0`. Each leg is cut where it
crosses the axis, the part beyond the axis is dropped, and a segment of the axis joins the point where the outline
reaches it to the point where it leaves it again. -/
def Leg.clipped (start : P2) (legs : List Leg) : Res (P2 × List Leg) := do
  let froms := start :: legs.map Leg.stop
  -- Each leg is split into pieces that each lie on one side of the axis.
  let pieces ← (froms.zip legs).mapM fun (a, l) => do
    match l with
    | .to b =>
      if a.1.sign * b.1.sign < 0 then
        let x : P2 := (0, a.2 + (b.2 - a.2) * a.1 / (a.1 - b.1))
        return [(a, Leg.to x), (x, Leg.to b)]
      else return [(a, l)]
    | .arc c ccw b =>
      let h2 := (a.1 - c.1) * (a.1 - c.1) + (a.2 - c.2) * (a.2 - c.2) - c.1 * c.1
      if h2.sign ≤ 0 then return [(a, l)]
      let h ← rootOf "where an arc crosses the axis" h2
      let xs := [((0 : Surd), c.2 - h), ((0 : Surd), c.2 + h)].filter fun x => x != a && x != b && Leg.before c a ccw x b
      let xs := match xs with | [x, y] => if Leg.before c a ccw x y then [x, y] else [y, x] | xs => xs
      return ((a :: xs).zip (xs ++ [b])).map fun (p, q) => (p, Leg.arc c ccw q)
    | .bend .. => throw "an outline with a conic, cut at the axis"
  -- An arc from the axis back to the axis lies on the positive side when it runs upward counterclockwise, passing
  -- through its rightmost point.
  let kept := pieces.flatten.filter fun (p, l) => match l with
    | .arc _ ccw q => if !p.1.isZero then p.1.sign > 0 else if !q.1.isZero then q.1.sign > 0 else ccw == Surd.lt p.2 q.2
    | l => (p.1 + l.stop.1).sign ≥ 0
  let (s, _) :: _ := kept | throw "an outline wholly past the axis"
  let (last, out) := kept.foldl (init := (s, ([] : List Leg))) fun (cur, out) (p, l) =>
    (l.stop, out ++ (if p == cur then [] else [Leg.to p]) ++ [l])
  return (s, if last == s then out else out ++ [.to s])

/-- `rounding l` is the outline of straight edges `l` with each vertex filleted with the radius given with it, as
its start point and its legs. A radius of 0 leaves the vertex sharp. -/
def rounding (l : List (P2 × Surd)) : Res (P2 × List Leg) := do
  let around := (l.drop (l.length - 1) ++ l).zip (l.zip (l.drop 1 ++ l.take 1))
  let parts ← around.mapM fun ((a, _), (p, r), (b, _)) => do
    if r.isZero then return ([.to p] : List Leg)
    let one := fun (q : P2) => do
      let d := (q.1 - p.1, q.2 - p.2)
      let len ← rootOf "a side's length" (d.1 * d.1 + d.2 * d.2)
      return ((d.1 / len, d.2 / len) : P2)
    let u ← one a
    let v ← one b
    -- The distance from the vertex to where the fillet starts is r / tan of half the angle between the edges.
    let cos := u.1 * v.1 + u.2 * v.2
    let sin := u.1 * v.2 - u.2 * v.1
    let off := r * (1 + cos) / sin.abs
    let s := (p.1 + u.1 * off, p.2 + u.2 * off)
    let t := (p.1 + v.1 * off, p.2 + v.2 * off)
    -- The fillet's centre is `r` from one edge, perpendicular to it, towards the other edge.
    let turn := sin.sign < 0        -- This is a left turn, coming along `-u` and going along `v`.
    let n := if turn then (u.2, -u.1) else (-u.2, u.1)
    return ([.to s, .arc (s.1 + n.1 * r, s.2 + n.2 * r) turn t] : List Leg)
  let legs := parts.flatten
  match legs with
  | Leg.to s :: rest => return (s, rest ++ [Leg.to s])
  | _ => throw "an outline of nothing"

/-- `solidly l` holds when some four of the points in `l` are not coplanar. -/
def solidly : List P3 → Bool
  | [] => false
  | p :: l => match l.find? (· != p) with
    | none => false
    | some q => match l.find? fun r => !((q - p).cross (r - p) == vec 0 0 0) with
      | none => false
      | some r => l.any fun s => !((q - p).dot ((r - p).cross (s - p))).isZero

/-- `hull points` is the convex hull of `points`. It is refused where they are all in one plane, and so span no solid. -/
def hull (points : List P3) : Solid :=
  if !solidly points then refused "a hull of points that are all in one plane" else
  -- We remove duplicates by syntactic comparison. A pair of copies of one point spans no plane, however each is written.
  let points := points.foldl (fun acc p => if acc.any (fun q => decide (q = p)) then acc else p :: acc) ([] : List P3)
  let planes := (Brep.pairs points).flatMap fun (p, q) => points.filterMap fun r =>
    let n := (q - p).cross (r - p)
    if n.isZero then none else
      let d := n.dot p
      let s := points.map fun x => (n.dot x - d).sign
      if s.all (· ≤ 0) then some (Surf.plane n d) else if s.all (· ≥ 0) then some (.plane (-n) (-d)) else none
  let planes := planes.foldl (fun acc s => if acc.any fun t => t.same s = some false then acc else s :: acc) []
  prim (planes.map (·, false)) (joinBoxes (points.map Box.point))

/-- `corners a b` is the list of vertices of the block between `a` and `b`. -/
def corners (a b : P3) : List P3 :=
  [a.x, b.x].flatMap fun x => [a.y, b.y].flatMap fun y => [a.z, b.z].map fun z => vec x y z

/-- `slidHull points d` is the volume swept by a convex solid with vertices `points` as it translates by `d`. A flat
convex part sweeps a solid too, unless `d` is parallel to its plane, which is refused as `hull` does. -/
def slidHull (points : List P3) (d : P3) : Solid := hull (points ++ points.map (· + d))

/-! ### Placing -/

/-- `upright s` is the solid `s`, drawn in the plane `y = 0` with its second coordinate pointing up. The point
`(x, y, z)` maps to `(x, -z, y)`. -/
def upright (s : Solid) : Res Solid := s.placed (vec 0 0 0) (vec 1 0 0) (vec 0 0 1) (vec 0 (-1) 0)
/-- `s.turned cos sin` is the solid `s` rotated about the z axis by the angle with cosine `cos` and sine `sin`. -/
def turned (s : Solid) (cos sin : Surd) : Res Solid :=
  s.placed (vec 0 0 0) (vec cos sin 0) (vec (-sin) cos 0) (vec 0 0 1)

/-! ### Offset faces -/

/-- `s.spheroid?` gives a spheroid as its centre and three semi-axes, the last along its axis and the first two of
equal length, together with whether the last is longer. -/
def Surf.spheroid? : Surf → Res (Option (P3 × P3 × P3 × P3 × Bool))
  | .quad c a p q s => do
    let m := p - q * q / (4 * s)
    if s.sign ≥ 0 || m.sign ≤ 0 then return none
    let o := c + a.smul (-(q / (2 * s)))
    let .circle _ _ u v _ ← Curve.mkCircle o a m | throw "no circle"
    let w := a.smul (← rootOf "a spheroid's length" (-(m / s)))
    return some (o, u, v, w, decide ((w.dot w - u.dot u).sign > 0))
  | _ => return none

/-- `Surf.huskOut c u v w long s t` is a spheroid's parallel surface, offset by `t` from the one at `s`. -/
def Surf.huskOut (c u v w : P3) (long : Bool) (s t : Surd) : Res Surf := do
  let (short, far) := if long then (u, w) else (w, u)
  if v.isZero && (s + t / (← rootOf "an ellipse's half axis" (u.dot u))).isZero then return .tube c u w
  let len ← rootOf "a spheroid's half axis" (far.dot far)
  let s := s + t / len
  if s.isZero then return .quad c w (u.dot u) 0 (-(u.dot u))
  if (s + short.dot short / far.dot far).sign < 0 then throw "a surface over an ellipse moved in past where its normals meet"
  return .husk c u v w long s

/-- `Surf.huskBox c u w long s` is a bounding box of a spheroid's parallel surface. -/
def Surf.huskBox (c u w : P3) (long : Bool) (s : Surd) : Box :=
  (Box.point c).grow (Iv.sqrtOfSquare (.ofSurd ((if long then w.dot w else u.dot u) * ((1 + s) * (1 + s))))).hi

/-- `s.out t` is the surface `s` offset outward along its normals by `t`, or inward where `t` is negative. It is
`none` where nothing is left of the region it bounds. -/
def Surf.out (s : Surf) (t : Surd) : Res (Option Surf) := do
  match s with
  | .plane n d => return some (.plane n (d + t * (← rootOf "a plane's normal" (n.dot n))))
  | .sphere c r2 =>
    let r := (← rootOf "a ball's radius" r2) + t
    return if r.sign ≤ 0 then none else some (.sphere c (r * r))
  | .cyl c a r2 =>
    let r := (← rootOf "a cylinder's radius" r2) + t
    return if r.sign ≤ 0 then none else some (.cyl c a (r * r))
  | .cone c a k2 =>
    -- Its apex moves back by t / sin.
    let sin ← rootOf "a cone's angle" (k2 / (1 + k2) * a.dot a)
    return some (.cone (c - a.smul (t / sin)) a k2)
  | .torus c a R r =>
    let r := r + t
    if r.sign ≤ 0 then return none
    return some (.torus c a R r)
  | .husk c u v w long s => return some (← Surf.huskOut c u v w long s t)
  | .plate c u w s =>
    let s := s + t / (← rootOf "a plate's half axis" (u.dot u))
    return if s.sign ≤ 0 then none else some (.plate c u w s)
  | .tube c u w =>
    let (u, w) ← squared u w
    if (u.dot u - w.dot w).isZero then
      let r := (← rootOf "a cylinder's radius" (u.dot u)) + t
      return if r.sign ≤ 0 then none else some (.cyl c (u.cross w) (r * r))
    return some (← Surf.huskOut c u (vec 0 0 0) w false 0 t)
  | _ =>
    let some (c, u, v, w, long) ← Surf.spheroid? s | throw s!"a {s.kind}'s surface moved out is none of these"
    if (u.dot u - w.dot w).isZero then
      let r := (← rootOf "a ball's radius" (u.dot u)) + t
      return if r.sign ≤ 0 then none else some (.sphere c (r * r))
    return some (← Surf.huskOut c u v w long 0 t)

/-- `b.extent` is a box containing everything the boundary `b` bounds, where one can be determined. It contains the
edges, and those faces that may extend past their edges. A planar face, or one on a cylinder, a cone or a slope round
an ellipse, is swept by straight lines from edge to edge, or to the cone's apex. A round along an ellipse is swept by
quarter circles that go from edge to edge the way neither passes. -/
def _root_.LeanKernel.Brep.extent (b : Brep) : Option Box := do
  let edges ← b.edges.mapM fun e => match e.ends, e.curve with
    | some _, .line .. => some ((e.corners.map Box.point).foldl Box.join (Box.point (e.corners.headD (vec 0 0 0))))
    | some (a, b), g@(.bow ..) => some ([g.point a, (g.shoulder a b).1, g.point b].map Box.point |>.foldl Box.join (Box.point (g.point a)))
    | some (.t a, .t b), g@(.cube ..) => some ((g.poles a b).map Box.point |>.foldl Box.join (Box.point (g.point (.t a))))
    | _, g => g.box?
  let used := b.edges.flatMap fun e => e.uses.map (·.surf)
  let faces ← (b.surfs.zipIdx.filter fun (_, i) => used.contains i || b.whole.any (·.1 = i)).mapM fun (s, i) => match s with
    | .plane .. | .cyl .. | .tube .. | .trough .. | .wall .. | .eave .. | .bead .. => some []
    | .plate c u w s => some [Surf.huskBox c u w false s]
    | .cone c _ _ | .horn c _ _ _ => some [Box.point c]
    | .husk c u v w long s => some (if v.isZero then [] else [Surf.huskBox c u w long s])
    | .sphere c r2 => some [(Box.point c).grow (Iv.sqrtOfSquare (.ofSurd r2)).hi]
    | .torus c _ R r => some [(Box.point c).grow (up (R.abs + r))]
    | .spun c a q => do
      let .circle _ _ e _ _ ← (Curve.mkCircle c a 1).toOption | none
      let (.ellipse m u w, _) ← (Surf.profile c a q e).toOption | none
      some [(Box.point c).grow ([m - c, u, w].foldl (fun l v => l + (Iv.sqrtOfSquare (.ofSurd (v.dot v))).hi) 0)]
    | .lathe c a o g k kb => do
      -- Its cubic runs from the first to the last of its rims and the points where it reaches the axis, and that piece lies
      -- in the convex hull of its four control points there. Revolved, it lies within the segment of the axis between their
      -- heights, enlarged by the farthest of them from the axis.
      let rims := b.edges.filterMap fun e => if !e.uses.any (·.surf == i) then none else match e.curve with
        | .circle m _ _ _ r2 => do Surf.latheAt o g k kb (← (rootOf "a circle's radius" r2).toOption) (a.dot (m - c) / a.dot a)
        | _ => none
      let rho : Poly := Poly.trim [o.1, kb * k.1, g.1, k.1]
      let ts := rims ++ (← (solved (rho.degree + 1) rho).toOption)
      let lo ← ts.foldl (fun x y => if y.lt x then y else x) <$> ts.head?
      let hi ← ts.foldl (fun x y => if x.lt y then y else x) <$> ts.head?
      let at_ := fun (t : Surd) => (o.1 + t * t * g.1 + (t * t * t + kb * t) * k.1, o.2 + t * t * g.2 + (t * t * t + kb * t) * k.2)
      let way := fun (t : Surd) => (2 * t * g.1 + (3 * t * t + kb) * k.1, 2 * t * g.2 + (3 * t * t + kb) * k.2)
      let third := (hi - lo) * Surd.ofRat (1 / 3)
      let poles := [at_ lo, ((at_ lo).1 + third * (way lo).1, (at_ lo).2 + third * (way lo).2),
        ((at_ hi).1 - third * (way hi).1, (at_ hi).2 - third * (way hi).2), at_ hi]
      let far := poles.foldl (fun r (p : Surd × Surd) => max r (up p.1.abs)) 0
      let ends := poles.map fun p => Box.point (c + a.smul p.2)
      some [(ends.foldl Box.join (ends.headD (Box.point c))).grow far]
    | _ => none
  joinBoxes (edges ++ faces.flatten)

/-- `boxed sides` is a part bounded by the surfaces `sides`, with its bounding box computed from its own boundary. -/
def boxed (sides : List (Surf × Bool)) : Res Solid := do
  -- Its planar sides alone may bound it. That gives a box to search for the other surfaces' intersections in.
  let flat := sides.filter fun (s, _) => match s with | .plane .. => true | _ => false
  let outer := (Brep.make (prim flat none)).toOption.bind Brep.extent
  if flat.length = sides.length && outer.isSome then return prim sides outer
  return prim sides ((← Brep.make (prim sides outer)).extent.or outer)

/-- `s.sharply t still` is the recipe `s` with each face offset outward by `t`, and the offset faces extended until
they meet so that edges stay sharp. The surfaces for which `still` holds do not move. For intersections and
differences of balls, half-spaces and the like, it is the solid of every point at least `-t` inside. A union is
refused, since its parts would each be offset separately. -/
def sharply (t : Surd) (still : Surf → Bool) : Solid → Res Solid
  | prim sides box => do
    let empty := prim [(.plane (vec 0 0 1) 0, false), (.plane (vec 0 0 (-1)) (-1), false)] (some ⟨(0, 0, 0), (0, 0, 0)⟩)
    -- A side that bounds no face of the part does not affect it, but would if it were offset, so we leave it out.
    let faces := (Brep.make (prim sides box)).toOption.map fun b =>
      ((b.edges.flatMap fun e => e.uses.map (·.surf)) ++ b.whole.map (·.1)).filterMap (b.surfs[·]?)
    let sides : List (Surf × Bool) := match faces with
      | some (f :: l) => sides.filter fun ((s, _) : Surf × Bool) => (f :: l).any fun t => (t.same s).isSome
      | _ => sides
    let l ← sides.mapM fun (s, flip) => do
      if still s then return some (some (s, flip))
      match ← Surf.out s (if flip then -t else t) with
      | some s => return some (some (s, flip))
      | none => return if flip then some none else none
    match l.mapM id with
    | none => return empty
    -- Offset inward, it stays inside its original box.
    | some l => if t.sign > 0 && box.isSome then boxed (l.filterMap id) else return prim (l.filterMap id) box
  | inter a b => do return inter (← a.sharply t still) (← b.sharply t still)
  | diff a b => do return diff (← a.sharply t still) (← b.sharply (-t) still)
  | union _ _ => throw "a union's faces are not moved one part at a time"
  | refused why => throw why

/-- `s.shell t opening` is the solid `s` minus everything more than `t` inside its faces. The faces on the surfaces
for which `opening` holds are left out, and they become the rim of the wall. -/
def shell (s : Solid) (t : Surd) (opening : Surf → Bool) : Res Solid := do
  return s \ (← s.sharply (-t) opening)

/-- `facing n d` selects as an opening the plane `n · x = d` with outward normal `n`. -/
def facing (n : P3) (d : Surd) : Surf → Bool := fun s => ((Surf.plane n d).same s) = some false

/-- `s.sector cos sin` is the part of the solid `s` from `+x` around to the angle with cosine `cos` and sine `sin`,
up to a full turn. -/
def sector (s : Solid) (cos sin : Surd) : Solid :=
  -- For more than half a turn, the rest of the turn is cut out.
  if sin.isZero && cos.sign > 0 then s else
  if sin.sign < 0 then s \ prim [(.plane (vec 0 1 0) 0, false), (.plane (vec sin (-cos) 0) 0, false)] none else
  s ∩ prim [(.plane (vec 0 (-1) 0) 0, false), (.plane (vec (-sin) cos 0) 0, false)] none

/-! ### Chamfers, from the solid's own edges -/

namespace PlaneEdges

/-! ### The edges of a solid of planes

The edges are found from the recipe, exactly. Each two planes meet in a line, and the other planes cross it at points
that cut it into pieces. Along a piece no plane changes side but those holding the line, and seen along the line those
are lines through a point, as two planes appear as edges in the view that shows their line as a point, where their
dihedral angle is measured (Hawk, *Descriptive Geometry*, 6.1). Those lines cut the view into sectors, and the recipe's
verdict at a sample of each sector and each ray between them decides whether the piece is an edge, and of which wedge.
The proofs are in `proofs/Proofs/Sectors.lean`, `Local.lean` and `EdgePlanes.lean`. -/

/-- `n · x - d` for a plane; zero for any other surface. -/
def lin : Surf → P3 → Surd
  | .plane n d, x => n.dot x - d
  | _, _ => 0

/-- The normal of a plane; zero for any other surface. -/
def normalOf : Surf → P3
  | .plane n _ => n
  | _ => vec 0 0 0

/-- The dot product of two vectors of a plane. -/
def dt (a b : P2) : Surd := a.1 * b.1 + a.2 * b.2

/-- The view along `e` of a normal `n`, in the frame of `u` and `e × u`. -/
def view (u e n : P3) : P2 := (n.dot u, n.dot (e.cross u))

/-- Zero, the directions along and across each line of a view, both ways, and the sums of two of them. Every
direction of the view is on the same side of each line as one of these. -/
def samples (ls : List P2) : List P2 :=
  let r := (0, 0) :: ls.flatMap fun (x, y) => [(x, y), (-x, -y), (-y, x), (y, -x)]
  r.flatMap fun a => r.map fun b => (a.1 + b.1, a.2 + b.2)

/-- A recipe's verdict from the side each of its surfaces gives. -/
def verdict : Solid → (Surf → Int) → Bool
  | .prim sides _, σ => sides.all fun (s, flip) => if flip then σ s > 0 else σ s ≤ 0
  | .union a b, σ => verdict a σ || verdict b σ
  | .inter a b, σ => verdict a σ && verdict b σ
  | .diff a b, σ => verdict a σ && !verdict b σ
  | .refused _, _ => false

/-- Whether a vector is zero. -/
def zero (v : P3) : Bool := v.x.isZero && v.y.isZero && v.z.isZero

/-- Whether the segment from `p` to `q` is an edge of the solid of planes `s` between the planes `n₁ · x = d₁` and
`n₂ · x = d₂`, convex or not: the planes hold it, no other plane crosses its inside, and seen along it the recipe is
the wedge at every sample of the view. -/
def isEdge (s : Solid) (p q n₁ n₂ : P3) (d₁ d₂ : Surd) (convex : Bool) : Bool :=
  let fs := s.surfsOf
  let e := q - p
  let on := fun f => (lin f p).isZero && (lin f q).isZero
  let ls := view n₁ e n₁ :: view n₁ e n₂ :: (fs.filter on).map fun f => view n₁ e (normalOf f)
  let side := fun (w : P2) (f : Surf) =>
    if on f then (dt (view n₁ e (normalOf f)) w).sign else (lin f p + lin f q).sign
  let inside := fun (n : P3) (w : P2) => (dt (view n₁ e n) w).sign ≤ 0
  let wedge := fun (w : P2) => if convex then inside n₁ w && inside n₂ w else inside n₁ w || inside n₂ w
  fs.all (· matches .plane ..) && !zero e && !zero (n₁.cross n₂) && n₁.dot p == d₁ && n₂.dot p == d₂ &&
    n₁.dot q == d₁ && n₂.dot q == d₂ && fs.all (fun f => on f || (lin f p * lin f q).sign ≥ 0) &&
    (samples ls).all fun w => verdict s (side w) == wedge w

/-- The pieces of the line where the planes `a` and `b` meet, cut by the points where the other planes cross it, each
given by two points of it: between two crossings with none between, and out from the first and the last crossing. -/
def pieces (planes : List (P3 × Surd)) (a b : P3 × Surd) : List (P3 × P3) :=
  let dir := a.1.cross b.1
  let x₀ := ((b.1.cross dir).smul a.2 + (dir.cross a.1).smul b.2).smul (1 / dir.dot dir)
  let at_ := fun t => x₀ + dir.smul t
  -- Where several planes cross at one point, the point is kept once, so that each piece is given once.
  let ts := (planes.filterMap fun (c, dc) =>
    let cd := c.dot dir
    if cd.isZero then none else some ((dc - c.dot x₀) / cd)).foldl (fun l t => if l.any (· == t) then l else t :: l) []
  let between := ts.flatMap fun t => ts.filterMap fun t' =>
    if t.lt t' && ts.all (fun u => !(t.lt u && u.lt t')) then some (at_ t, at_ t') else none
  let ends := ts.flatMap fun t =>
    (if ts.all (fun u => !u.lt t) then [(at_ (t - 1), at_ t)] else []) ++
      (if ts.all (fun u => !t.lt u) then [(at_ t, at_ (t + 1))] else [])
  if ts.isEmpty then [(x₀, at_ 1)] else between ++ ends

/-- The plane of a surface, refused for any other surface. -/
def planeOf : Surf → Res (P3 × Surd)
  | .plane n d => pure (n, d)
  | _ => throw "a solid to chamfer all round that is not made only of planes"

/-- Every piece of every line where two of the planes meet, with the two planes turned each way. -/
def tries (planes : List (P3 × Surd)) : List (P3 × P3 × P3 × P3 × Surd × Surd) :=
  (Brep.pairs planes).flatMap fun (a, b) =>
    if zero (a.1.cross b.1) then [] else (pieces planes a b).flatMap fun (p, q) =>
      [((1 : Surd), (1 : Surd)), (1, -1), (-1, 1), (-1, -1)].map fun (σ, τ) =>
        (p, q, a.1.smul σ, b.1.smul τ, σ * a.2, τ * b.2)

/-- The unit vector from an edge along `e` into the face of normal `n`, square to both, away from the other face's
normal `m`. -/
def into (e n m : P3) : Res P3 := do
  let w := n.cross e
  let w := if (w.dot m).sign > 0 then -w else w
  return w.smul (← rootOf "an edge's length" (w.dot w)).inv

/-- The convex edges of a solid made only of planes, found from its recipe: each by its ends and, for each face, the
unit vector from it into the face, square to it. Refused for a solid with a concave edge. -/
def edges (s : Solid) : Res (List (P3 × P3 × P3 × P3)) := do
  let ts := tries (← s.surfsOf.mapM planeOf)
  if ts.any fun (p, q, n₁, n₂, d₁, d₂) => isEdge s p q n₁ n₂ d₁ d₂ false then
    throw "a solid to chamfer all round that is not convex"
  (ts.filter fun (p, q, n₁, n₂, d₁, d₂) => isEdge s p q n₁ n₂ d₁ d₂ true).mapM fun (p, q, n₁, n₂, _, _) =>
    return (p, q, ← into (q - p) n₁ n₂, ← into (q - p) n₂ n₁)

end PlaneEdges

/-- `chamferAll s d corners` is the convex polyhedral solid `s` with every edge chamfered back by `d` along both its
faces. With `corners`, each vertex is cut flat too, through the points on its faces at distance `d` from both
edges. -/
def chamferAll (s : Solid) (d : Surd) (corners : Bool) : Res Solid := do
  let edges ← PlaneEdges.edges s
  let cut := fun (p q r inside : P3) =>
    let n := (q - p).cross (r - p)
    let n := if (n.dot (inside - p)).sign > 0 then -n else n
    halfSpace n (n.dot p)
  let bevels := edges.map fun (p, q, i, j) =>
    cut (p + i.smul d) (q + i.smul d) (p + j.smul d) (p + (i + j).smul (2 * d))
  let s' := bevels.foldl (· ∩ ·) s
  if !corners then return s'
  let points := (edges.flatMap fun (p, q, _, _) => [p, q]).foldl
    (fun acc p => if acc.contains p then acc else p :: acc) ([] : List P3)
  points.foldlM (init := s') fun s' p => do
    -- We collect the edges at the vertex, each with its outgoing direction and its faces' inward directions.
    let at_ := edges.filterMap fun (a, b, i, j) =>
      if a == p then some (b - a, i, j) else if b == p then some (a - b, i, j) else none
    -- On a face with edges along `v` and `w` and inward directions `i` and `j`, we take the point at distance `d`
    -- from both.
    let marks := (Brep.pairs at_).filterMap fun ((v, i, i'), (w, j, j')) =>
      let n := v.cross w
      let pick := fun (a b : P3) => if (n.dot a).isZero then some a else if (n.dot b).isZero then some b else none
      match pick i i', pick j j' with
      | some i, some j =>
        -- The point is `p + x v + y w`, where `(x v + y w) · i = d` and `(x v + y w) · j = d`. We use
        -- `v · i = 0 = w · j`.
        some (p + v.smul (d / v.dot j) + w.smul (d / w.dot i))
      | _, _ => none
    match marks with
    | a :: b :: c :: rest =>
      let n := (b - a).cross (c - a)
      if !(rest.all fun q => (n.dot (q - a)).isZero) then throw "a corner with no one plane to cut it"
      let into := at_.foldl (fun acc (v, _, _) => acc + v) (vec 0 0 0)
      return s' ∩ cut a b c (a + into)
    | _ => throw "a corner of fewer than three faces"

end Solid
end LeanKernel
