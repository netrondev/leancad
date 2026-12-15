/-
A face's measures in floating point, where its edges have no closed form: what `Face.measure` finds
by Green's theorem in exact numbers, found here by the same line integrals, worked out by Gauss's rule.

A surface of revolution about `a` is told by `θ`, the turn about it, and how far along its outline a
point is. With `G` the area from the outline's start up to there, to a radian round, a face's area is
`-∮ G dθ` round its edges; and so for the integral of `(x - c) · n`. Where the outline closes on itself
or on the axis at both ends, that is so but for whole surfaces more or less, and a face is less than one.

No tolerance is chosen: each piece is halved until that changes it by no more than the whole sum's
rounding, or by no less than half of what it did two halvings before.
-/
import LeanKernel.Brep
namespace LeanKernel
open scoped FloatConst

/-- A smooth piece of a path, run from 0 to 1: its place and its rate. -/
abbrev Stretch := Float → F3 × F3

def Stretch.back (s : Stretch) : Stretch := fun t => let (p, v) := s (1 - t); (p, v.smul (-1))

def halfPi : Float := 1.5707963267948966

/-- Between two knots of an arc, kept to both its surfaces: the place on them in the plane across the
cubic there, and how that goes on. -/
def Arc.stretch (a b : Held) (p q : F3 × F3) (from_ to : Float) : Stretch :=
  -- (The cubic is off by far less than it bends away from the line between its ends.)
  let bow := F3.len ((Arc.amid p q 0.5).1 - (p.1 + q.1).smul 0.5)
  fun t =>
  let s := from_ + (to - from_) * t
  let (m, w) := Arc.amid p q s
  let x := Arc.settle a b m m w bow
  let n := (a.grad x).cross (b.grad x)
  let v := p.1.smul (12 * s - 6) + p.2.smul (6 * s - 4) + q.1.smul (6 - 12 * s) + q.2.smul (6 * s - 2)
  let k := (w.dot w - (x - m).dot v) / n.dot w
  -- (Where the two surfaces have one way out no way along both is told but the cubic's.)
  (x, (if k.isFinite then n.smul k else w).smul (to - from_))

/-- An edge as smooth pieces, the way its curve goes. -/
def Edge.stretches (e : Edge) : Res (List Stretch) := do
  match e.curve, e.ends with
  | .line p v, some (.t a, .t b) =>
    let o := P3.float (p + v.smul a); let w := P3.float (v.smul (b - a))
    return [fun t => (o + w.smul t, w)]
  | .traced g, some (.t a, .t b) =>
    let (a, b) := (Surd.float a, Surd.float b)
    let knots := g.floats
    let (one, two) := (g.a.held, g.b.held)
    return (List.range g.size).filterMap fun i =>
      let lo := max 0 (a - i.real); let hi := min 1 (b - i.real)
      if lo < hi then some (Arc.stretch one two knots[i]! knots[i + 1]! lo hi) else none
  | g, ends =>
    let some (c, u, w) := g.frame? | throw "an edge with no ends"
    let (c, u, w) := (P3.float c, P3.float u, P3.float w)
    let (a, by_) := match ends with
      | some (.turn x y, .turn x' y') =>
        let d := turnFrom (x, y) (x', y')
        let d := Float.atan2 (Surd.float d.2) (Surd.float d.1)
        (Float.atan2 (Surd.float y) (Surd.float x), if d ≤ 0 then d + tau else d)
      | _ => (0, tau)
    let n := (by_ / halfPi).ceil.toUInt64.toNat
    let k := by_ / n.real
    return (List.range n).map fun i t =>
      let x := a + k * (i.real + t)
      (c + u.smul x.cos + w.smul x.sin, (w.smul x.cos - u.smul x.sin).smul k)

/-- Closed all round: where one piece ends a little off the next one's start, straight across. -/
def looped (l : List Stretch) : List Stretch :=
  (l.zip (l.drop 1 ++ l.take 1)).flatMap fun (s, next) =>
    let p := (s 1).1; let w := (next 0).1 - p
    if F3.len w == 0 then [s] else [s, fun t => (p + w.smul t, w)]

/-- Gauss's rule of eight places, from 0 to 1. -/
def gauss : List (Float × Float) :=
  [(0.019855071751231884, 0.05061426814518813), (0.10166676129318664, 0.11119051722668724),
   (0.2372337950418355, 0.15685332293894363), (0.4082826787521751, 0.181341891689181),
   (0.591717321247825, 0.181341891689181), (0.7627662049581645, 0.15685332293894363),
   (0.8983332387068134, 0.11119051722668724), (0.9801449282487681, 0.05061426814518813)]

/-- How a surface is measured along a path on it, from its own point `c`: for a place and a rate there, the rate
of the turn; the turn itself and the way round the outline, where that can go all round; and, for the latter as it
has been followed, the area from the outline's start and the integral of `(x - c) · n`, to a radian. -/
structure Gauge where
  turn : F3 → F3 → Float
  angle : F3 → Float := fun _ => 0
  round : F3 → Float := fun _ => 0
  upTo : F3 → Float → Float × Float
  /-- Both for the outline all the way, where it closes. -/
  whole : Option (Float × Float) := none

/-- What is summed round a loop: half of `x × dx`, the area, `(x - c) · n`, and the turn. -/
structure Sums where
  x : Float := 0
  y : Float := 0
  z : Float := 0
  area : Float := 0
  about : Float := 0
  turn : Float := 0

def Sums.zip (f : Float → Float → Float) (a b : Sums) : Sums :=
  ⟨f a.x b.x, f a.y b.y, f a.z b.z, f a.area b.area, f a.about b.about, f a.turn b.turn⟩

instance : Add Sums := ⟨Sums.zip (· + ·)⟩

/-- The most that one is of the other, place by place; of nothing there is none. -/
def Sums.most (a size : Sums) : Float :=
  let r := a.zip (fun x z => if z > 0 then x.abs / z else 0) size
  max (max (max r.x r.y) (max r.z r.area)) (max r.about r.turn)

/-- The rule over a part of a piece, come to with the outline followed to `at_`: its sums, where the outline is
followed to, and the sizes of what was summed. -/
def Gauge.rule (g : Gauge) (s : Stretch) (lo hi at_ : Float) : Sums × Float × Sums :=
  gauss.foldl (fun (sum, at_, size) (t, k) =>
    let (x, v) := s (lo + (hi - lo) * t)
    let r := g.round x
    let at_ := r + tau * ((at_ - r) / tau).round
    let (area, about) := g.upTo x at_
    let d := g.turn x v
    let m := x.cross v
    let k := k * (hi - lo)
    let one : Sums := ⟨m.x / 2 * k, m.y / 2 * k, m.z / 2 * k, -(area * d * k), -(about * d * k), d * k⟩
    (sum + one, at_, size.zip (fun a b => a + b.abs) one)) (({} : Sums), at_, ({} : Sums))

/-- The same, halved as far as that tells: `was` is what the two halvings before changed it by. (A double has no more
than 52 halvings of a piece to tell apart.) -/
def Gauge.fine (g : Gauge) (s : Stretch) (size : Sums) : Nat → Float → Float → Float → Sums → Float × Float → Sums × Float
  | 0, _, _, at_, whole, _ => (whole, at_)
  | n + 1, lo, hi, at_, whole, was =>
    let mid := (lo + hi) / 2
    let (a, at1, _) := g.rule s lo mid at_
    let (b, at2, _) := g.rule s mid hi at1
    let off := ((a + b).zip (· - ·) whole).most size
    if off ≤ (2.0 : Float).pow (-52) || off ≥ was.1 / 2 || off.isNaN then (a + b, at2) else
    let (a, at1) := g.fine s size n lo mid at_ a (was.2, off)
    let (b, at2) := g.fine s size n mid hi at1 b (was.2, off)
    (a + b, at2)

/-- The sums round one loop. -/
def Gauge.around (g : Gauge) (l : List Stretch) : Sums :=
  let start := match l with | s :: _ => (s 0).1 | [] => ⟨0, 0, 0⟩
  let r := g.round start
  let (first, _, size) := l.foldl (fun (l, at_, size) s =>
    let (sum, to, sized) := g.rule s 0 1 at_
    ((s, sum) :: l, to, size + sized)) (([] : List (Stretch × Sums)), r, ({} : Sums))
  let never : Float := 1 / 0
  let (sum, at_) := first.reverse.foldl (fun (sum, at_) (s, whole) =>
    let (one, to) := g.fine s size 52 0 1 at_ whole (never, never)
    (sum + one, to)) (({} : Sums), r)
  match g.whole with
  | none => sum
  | some (area, about) =>
    -- (Gone round the outline, it is as if cut where it started.)
    let gone := ((at_ - r) / tau).round * g.angle start
    { sum with area := sum.area + gone * area, about := sum.about + gone * about }

/-- A point from a surface's own, about an axis of length one: how far along it and how far out. -/
def axial (a x : F3) : Float × Float := let h := a.dot x; (h, F3.len (x - a.smul h))

/-- The turn about an axis, and its rate. -/
def turning (a : F3) : (F3 → F3 → Float) × (F3 → Float) :=
  let (e, f) := frameF a
  (fun x v => let w := x - a.smul (a.dot x); a.dot (w.cross v) / w.dot w, fun x => Float.atan2 (f.dot x) (e.dot x))

/-- A whole number from `-s` to `s` each way, none all zero, one of each two that face each other: ways all round. -/
def waysRound : List F3 :=
  ([-1, 0, 1].flatMap fun (x : Float) => [-1, 0, 1].flatMap fun (y : Float) => [-1, 0, 1].map fun (z : Float) => (⟨x, y, z⟩ : F3)).filterMap fun v =>
    if v.x * 9 + v.y * 3 + v.z > 0 then some (F3.unit v) else none

/-- A ball's, of radius `r`: about an axis as far as may be from the points it is to go by. -/
def Gauge.ball (r : Float) (by_ : List F3) : Gauge :=
  let reach := fun (a : F3) => by_.foldl (fun (m : Float) x => max m (a.dot x).abs) 0
  let a := waysRound.foldl (fun best a => if reach a < reach best then a else best) ⟨0, 0, 1⟩
  { turn := (turning a).1, upTo := fun x _ => let s := r * (a.dot x + r); (s, r * s), whole := some (2 * r * r, 2 * r * r * r) }

/-- The integral of `√(α h² + β h + γ)`. -/
def rootSquare (α β γ h : Float) : Float :=
  if α == 0 then if β == 0 then γ.sqrt * h else 2 / (3 * β) * (max 0 (β * h + γ)).pow 1.5
  else
    let t := h + β / (2 * α); let d := γ - β * β / (4 * α)
    let s := (max 0 (α * t * t + d)).sqrt
    let log := if d == 0 then 0 else if α > 0 then d / α.sqrt * (α.sqrt * t + s).abs.log
      else d / (-α).sqrt * (max (-1) (min 1 (t * (-α / d).sqrt))).asin
    (t * s + log) / 2

def Surf.gauge (s : Surf) (by_ : List F3) : Res Gauge := do
  let about := fun (a : P3) => F3.unit (P3.float a)
  match s with
  | .plane .. => return { turn := fun _ _ => 0, upTo := fun _ _ => (0, 0) }
  | .cyl _ a r2 =>
    let a := about a; let r := (Surd.float r2).sqrt
    return { turn := (turning a).1, upTo := fun x _ => let s := r * a.dot x; (s, r * s) }
  | .cone _ a k2 =>
    let a := about a; let k2 := Surd.float k2; let m := (k2 * (1 + k2)).sqrt / 2
    return { turn := (turning a).1, upTo := fun x _ => let h := a.dot x; (m * h * h, 0) }
  | .sphere _ r2 => return .ball (Surd.float r2).sqrt by_
  | .torus _ a R r =>
    let a := about a; let (R, r) := (Surd.float R, Surd.float r)
    let (turn, angle) := turning a
    let round := fun x => let (h, out) := axial a x; Float.atan2 h (out - R)
    let up := fun (t : Float) => (r * (R * t + r * t.sin),
      r * ((R * R + r * r) * t.sin + R * r * ((2 * t).sin / 4 + 1.5 * t)))
    let stop := if R > r then tau / 2 else (-(R / r)).acos
    let (a0, b0) := up (-stop); let (a1, b1) := up stop
    return { turn, angle, round, whole := some (a1 - a0, b1 - b0), upTo := fun _ t => let (x, y) := up t; (x - a0, y - b0) }
  | .quad _ a p q s =>
    let len := F3.len (P3.float a); let a := about a; let (p, q, s) := (Surd.float p, Surd.float q, Surd.float s)
    let l2 := len * len
    let up := fun (h : Float) => (rootSquare (s * (l2 + s)) (q * (l2 + s)) (l2 * p + q * q / 4) h, len * (p * h + q * h * h / 4))
    let disc := q * q - 4 * p * s
    -- (The outline's start is where it comes to the axis, on the side of that the place is.)
    let tips : Option (Float × Float) := if s == 0 then (if q == 0 then none else some (-(p / q), -(p / q)))
      else if disc < 0 then none else let x := (-q - disc.sqrt) / (2 * s); let y := (-q + disc.sqrt) / (2 * s); some (min x y, max x y)
    let start := fun (h : Float) => match tips with
      | none => 0
      | some (lo, hi) => if s < 0 || h < (lo + hi) / 2 then lo else hi
    let to := fun (h k : Float) => let (x, y) := up h; let (x', y') := up k; (x - x', y - y')
    return { turn := (turning a).1, upTo := fun x _ => let h := a.dot x / len; to h (start h),
             whole := if s < 0 then tips.map fun (lo, hi) => to hi lo else none }
  | .tube _ u w =>
    let (u, w) := (P3.float u, P3.float w); let n := u.cross w; let len := F3.len n; let a := F3.unit n
    let m := w.cross n; let k := n.cross u
    let (m, k) := (m.smul (1 / u.dot m), k.smul (1 / w.dot k))
    return { turn := fun x v => m.dot x * k.dot v - k.dot x * m.dot v,
             upTo := fun x _ => let h := a.dot x; (h * F3.len (w.smul (m.dot x) - u.smul (k.dot x)), len * h) }
  | s => throw s!"a {s.kind}'s face with edges is not measured"

/-- A surface's own point, as `Face.measure` takes it. -/
def Surf.centre : Surf → P3
  | .plane n d => n.smul (d / n.dot n)
  | .sphere c _ | .cyl c .. | .cone c .. | .torus c .. | .quad c .. | .tube c .. | .egg c .. | .saddle c .. => c

/-- What the loops of a face on a surface come to about its own point, each with its edges the way the face goes along
them: the vector area, the area and the integral of `(x - c) · n`; and the parts the face is in. -/
def Surf.near (s : Surf) (out : Bool) (loops : List (List (Edge × Bool))) : Res (F3 × Float × Float × Int) := do
  let c := P3.float s.centre
  let loops ← loops.mapM fun l => do
    let l ← l.mapM fun (e, fwd) => do let l ← e.stretches; return if fwd then l else l.reverse.map Stretch.back
    return (looped l.flatten).map fun (s : Stretch) => ((fun t => let (p, v) := s t; (p - c, v)) : Stretch)
  let gauge ← s.gauge (loops.flatten.flatMap fun s => [(s 0).1, (s 0.5).1])
  let sums := loops.map gauge.around
  let sign : Float := if out then 1 else -1
  let vector := sums.foldl (fun (v : F3) x => v + ⟨x.x, x.y, x.z⟩) ⟨0, 0, 0⟩
  if let .plane n _ := s then
    let n := (F3.unit (P3.float n)).smul sign
    return (vector, vector.dot n, 0, (sums.filter fun x => (⟨x.x, x.y, x.z⟩ : F3).dot n > 0).length)
  let area := sign * sums.foldl (fun t x => t + x.area) 0
  let about := sign * sums.foldl (fun t x => t + x.about) 0
  match gauge.whole with
  | none =>
    let round := (sums.filter fun x => x.turn.abs > tau / 2).length
    let tip := match s with | .cyl .. | .tube .. => false | _ => true
    let n := if tip then (round + 1) / 2 else round / 2
    return (vector, area, sign * about, if n = 0 then loops.length else n)
  | some (w, v) =>
    let k := (area / (tau * w)).floor
    let over := sums.foldl (fun t x => t + (let y := sign * x.area / (tau * w); y - y.floor)) 0
    return (vector, area - k * tau * w, sign * (about - k * tau * v), max 1 (loops.length - over.floor.toInt64.toInt))

end LeanKernel
