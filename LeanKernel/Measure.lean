/-
A solid's volume and area in closed form, from its faces' edges.

A face's vector area is half the integral of `x × dx` round its edges, whatever surface it
lies on. The volume is a third of the integral of `x · n`: about a point `c` of the surface's
own (a plane's point, an axis, a centre, an apex) that is `c` times the vector area and, as
`(x - c) · n` is the same all over, a known multiple of the area. Each area comes from the
edges too: Green's theorem on a cylinder and a cone, Gauss and Bonnet's on a ball.

A face whose edges have no closed form, or whose measures are none, has them in floating point
(`Near.lean`), and the report says so.
-/
import LeanKernel.Near
namespace LeanKernel

/-- An edge as one face goes along it. -/
structure Coedge where
  edge : Edge
  fwd : Bool
deriving Repr, Inhabited

structure Face where
  surf : Surf
  out : Bool
  loops : List (List Coedge)
deriving Repr, Inhabited

namespace Coedge

def ends (c : Coedge) : Option (P3 × P3) :=
  c.edge.ends.map fun (a, b) =>
    let (p, q) := c.edge.tips.getD (c.edge.curve.point a, c.edge.curve.point b)
    if c.fwd then (p, q) else (q, p)

/-- The ways it sets out and comes in. -/
def ways (c : Coedge) : Option (P3 × P3) :=
  c.edge.ends.map fun (a, b) =>
    let p := c.edge.curve.way a; let q := c.edge.curve.way b
    if c.fwd then (p, q) else (-q, -p)

/-- The angle between two turns, from 0 up to a whole one. -/
def angle (a b : Surd × Surd) : Val :=
  let (c, s) := turnFrom a b
  if s.sign < 0 then 2 * Val.pi - Val.acos c else Val.acos c

/-- The angle an arc turns through about its circle's axis. -/
def sweep (c : Coedge) : Val :=
  let v := match c.edge.ends with
    | some (.turn x y, .turn x' y') => angle (x, y) (x', y')
    | _ => 2 * Val.pi
  if c.fwd then v else -v

/-- Half the integral of `x × dx` along it. -/
def moment (c : Coedge) : Res (V3 Val) := do
  if let .traced g := c.edge.curve then
    -- (Roughly, by the chords between its points: it only tells one side from the other.)
    let some (.t a, .t b) := c.edge.ends | throw "an arc with no ends"
    let l := g.part (Surd.float a) (Surd.float b)
    let one := fun ((p, _), (q, _)) => (p.cross (q - p) : F3)
    let sum := (l.zip (l.drop 1)).foldl (fun acc x => acc + one x) (⟨0, 0, 0⟩ : F3)
    return V3.of (F3.exact (sum.smul (if c.fwd then 0.5 else -0.5)))
  match c.edge.curve.frame? with
  | none =>
    let some (p, q) := c.ends | throw "a line with no ends"
    return (V3.of ((p.cross q).smul (Surd.ofRat (1 / 2))))
  | some (o, u, w) =>
    let turned := (V3.of ((u.cross w).smul (Surd.ofRat (1 / 2))) : V3 Val).smul c.sweep
    match c.ends with
    | none => return turned
    | some (p, q) => return V3.of ((o.cross (q - p)).smul (Surd.ofRat (1 / 2))) + turned

end Coedge

/-- Which of some edges out of a point the face goes on along, having come in by `last`: the
face lies to the left, so the first one clockwise from the way back. Of two that set out alike
the one that bends more that way is the later. -/
def onward (n : P3) (last : Coedge) (outs : List Coedge) : Res (Option Coedge) := do
  match outs, last.ways with
  | [], _ => return none
  | [c], _ => return some c
  | c :: rest, some (_, i) =>
    let bend := fun (c : Coedge) (start : Bool) => c.edge.ends.bind fun (a, b) => c.edge.curve.bend (if c.fwd = start then a else b)
    -- Whether one of two that set out along `o` bends more to its right than the other.
    let right := fun (o : P3) (x y : Option P3) => (match x, y with | some x, some y => ((x - y).dot (o.cross n)).sign | _, _ => 0 : Int)
    let turn := fun (c : Coedge) => ((c.ways.map (·.1)).getD (vec 0 0 0), bend c true)
    -- `x` before `y`, turns from just above nothing up to a whole one.
    let before := fun ((x, u) : P3 × Option P3) ((y, v) : P3 × Option P3) => show Option Bool from
      -- (The cosine and sine, the sine `n`'s length too long: that changes no order.)
      let (c, s) := ((-i).dot x, (x.cross (-i)).dot n); let (c', s') := ((-i).dot y, (y.cross (-i)).dot n)
      let part := fun (o : P3) (w : Option P3) (c s : Surd) =>
        if s.sign > 0 then 1 else if s.sign < 0 then 3 else if c.sign < 0 then 2 else if right o w (bend last false) > 0 then 0 else 4
      let p : Nat := part x u c s; let q := part y v c' s'
      if p ≠ q then some (decide (p < q)) else
        let k := (c * s' - s * c').sign
        let k := if k = 0 then -(right x u v) else k
        if k = 0 then none else some (decide (k > 0))
    let best ← rest.foldlM (init := c) fun best d => do
      let some sooner := before (turn d) (turn best) | throw "two edges leave a corner one way"
      return if sooner then d else best
    return some best
  | c :: _, none => return some c

def Coedge.is (c d : Coedge) : Bool := c.fwd = d.fwd && c.edge.ends == d.edge.ends && c.edge.curve == d.edge.curve

/-- The loop on from the end of `last` back to `first`, with the edges not used. `out` is the
way out of the face at a point. -/
def follow (out : P3 → P3) (first : Coedge) : Nat → Coedge → List Coedge → Res (List Coedge × List Coedge)
  | 0, _, _ => .error "a loop does not close"
  | fuel + 1, last, rest => do
    let some (_, here) := last.ends | return ([], rest)
    let at_ := fun (c : Coedge) => c.ends.any (·.1 == here)
    let outs := rest.filter at_ ++ (if at_ first then [first] else [])
    match ← onward (out here) last outs with
    | none => throw s!"a loop is open at {here}"
    | some c =>
      if c.is first then return ([], rest)
      let (loop, rest) ← follow out first fuel c (rest.filter fun d => !d.is c)
      return (c :: loop, rest)

def loopsOf (out : P3 → P3) : Nat → List Coedge → Res (List (List Coedge))
  | _, [] => .ok []
  | 0, _ => .error "too many loops"
  | fuel + 1, c :: rest =>
    match c.ends with
    | none => do return [c] :: (← loopsOf out fuel rest)
    | some _ => do
      let (loop, rest) ← follow out c (rest.length + 1) c rest
      return (c :: loop) :: (← loopsOf out fuel rest)

/-- The faces, one to a surface and the way it looks (its parts are counted by `Face.parts`). -/
def Brep.faces (b : Brep) : Res (List Face) := do
  let made ← (b.surfs.zipIdx.flatMap fun (s, i) => [(s, i, true), (s, i, false)]).filterMapM
    fun (s, i, out) => do
      let own := b.edges.flatMap fun e =>
        (e.uses.filter fun u => u.surf = i && u.out = out).map fun u => (⟨e, u.fwd⟩ : Coedge)
      if own.isEmpty then return none
      return some ⟨s, out, ← loopsOf (fun p => if out then s.grad p else -(s.grad p)) own.length own⟩
  let whole := b.whole.filterMap fun (i, out) => (b.surfs[i]?).map fun s => (⟨s, out, []⟩ : Face)
  return made ++ whole

/-- What shares something is one's: by that the faces are put in shells, each given by the edges it has, and
the corners of faces in vertices. -/
def shells : Nat → List (Nat × List Nat) → List (List Nat)
  | 0, _ => []
  | _, [] => []
  | fuel + 1, (f, es) :: rest =>
    let rec grow : Nat → List Nat → List Nat → List (Nat × List Nat) → List Nat × List (Nat × List Nat)
      | 0, got, _, rest => (got, rest)
      | fuel + 1, got, es, rest =>
        let (more, rest) := rest.partition fun (_, l) => l.any es.contains
        if more.isEmpty then (got, rest)
        else grow fuel (got ++ more.map (·.1)) (more.flatMap (·.2)) rest
    let (got, rest) := grow rest.length [f] es rest
    got :: shells fuel rest

/-- Which of the boundary's edges it goes along. -/
def Coedge.number (c : Coedge) (b : Brep) : Option Nat :=
  b.edges.findIdx? fun e => e.uses == c.edge.uses && e.curve == c.edge.curve && e.ends == c.edge.ends

/-- The vertices, each with the ends of edges there, `2i` the start of edge `i` and `2i + 1` its end. Faces are
about one vertex that are joined by edges there: where others only touch them, those have a vertex of their own. -/
def Brep.vertices (b : Brep) (faces : List Face) : List (P3 × List Nat) :=
  let corners := faces.flatMap fun f => f.loops.flatMap fun l => (l.zip (l.drop 1 ++ l.take 1)).filterMap fun (c, d) => do
    let (_, p) ← c.ends
    return (p, [2 * (← c.number b) + c.fwd.toNat, 2 * (← d.number b) + (!d.fwd).toNat])
  (shells corners.length (corners.zipIdx.map fun (c, i) => (i, c.2))).filterMap fun l => do
    let own := l.filterMap (corners[·]?)
    return ((← own.head?).1, own.flatMap (·.2))

namespace Face

/-- What a face comes to: its vector area, its area, the integral of `(x - c) · n` about its
surface's own point `c`, and how many parts it is in. -/
structure Part where
  vector : V3 Val
  /-- None where it is no closed form here. -/
  area : Option Val
  about : Val
  centre : P3
  parts : Int

def signed (out : Bool) (v : Val) : Val := if out then v else -v

/-- How far out of `c` along `a` (of any length, `len`) a circle's centre lies. -/
def height (c a : P3) (len : Surd) (g : Curve) : Surd :=
  match g with
  | .circle o .. => a.dot (o - c) / len
  | _ => 0

/-- A coedge's turn about an axis: nothing along a line. -/
def turnAbout (a : P3) (c : Coedge) : Val :=
  match c.edge.curve.frame? with
  | some (_, u, w) => if (a.dot (u.cross w)).sign < 0 then -c.sweep else c.sweep
  | none => 0

/-- The integral of the height along `a` above `o`, over the turn about it. -/
def heightTurn (o a : P3) (len : Surd) (c : Coedge) : Val :=
  match c.edge.curve.frame? with
  | none => 0
  | some (m, u, w) =>
    let flat := Val.ofSurd (a.dot (m - o) / len) * c.sweep
    let v := match c.edge.ends with
      | some (.turn x y, .turn x' y') =>
        let d := (a.dot u * (y' - y) - a.dot w * (x' - x)) / len
        flat + Val.ofSurd (if c.fwd then d else -d)
      | _ => flat
    if (a.dot (u.cross w)).sign < 0 then -v else v

/-- Faces on a tube: the loops that run round it bound them in twos. -/
def bands (a : P3) (loops : List (List Coedge)) (tip : Bool) : Int :=
  let round := loops.filter fun l => !((Val.sum (l.map (turnAbout a))).terms.isEmpty)
  let flat := loops.length - round.length
  let n : Int := if tip then (round.length + 1) / 2 else round.length / 2
  -- (One that does not run round is a hole where there is a band, else a face of its own.)
  if n = 0 then flat else n

/-- A band of a ring between two circles: the circles, and the turn each is at, round the tube
where they are `about` the axis, about the axis where they go round the tube. -/
structure Span where
  /-- None where the surface comes to its axis. -/
  first : Option Coedge
  last : Option Coedge
  start : Surd × Surd
  stop : Surd × Surd
  about : Bool

/-- The bands a face on a ring is in, where whole circles of one kind bound it. -/
def ringSpans (f : Face) : Res (List Span) := do
  let .torus c a R r := f.surf | throw "a ring is wanted"
  let all := f.loops.flatten
  let len ← rootOf "a torus's axis" (a.dot a)
  if all.any fun e => e.edge.ends.isSome then throw "a torus's face with corners is not measured"
  let go := fun (e : Coedge) => (e.fwd = f.out)   -- as if looked at from out of the ring
  let tip ← if (R - r).sign > 0 then pure none else do
    let co := -(R / r)
    let si ← rootOf "where a torus meets its axis" (1 - co * co)
    pure (some ((co, -si), (co, si)))
  -- From each circle with the face on its left on to the next the other way.
  let next := fun (about : Bool) (l : List ((Surd × Surd) × Bool)) =>
    let l : List (Option Coedge × (Surd × Surd) × Bool) := (all.map some).zip l
    -- An apple or a lemon goes from the axis round to the axis.
    let l : List (Option Coedge × (Surd × Surd) × Bool) := match tip with
      | none => l
      | some (bottom, top) =>
        let l := sortBy (fun (x y : Option Coedge × (Surd × Surd) × Bool) => turnLt (turnFrom bottom x.2.1) (turnFrom bottom y.2.1)) l
        let l := if (l.head?.map (·.2.2)).getD false then l else (none, bottom, true) :: l
        if (l.getLast?.map (·.2.2)).getD true then l ++ [(none, top, false)] else l
    let stops := l.filter (!·.2.2)
    (l.filter (·.2.2)).mapM fun (e, s, _) =>
      match sortBy (fun x y => turnLt (turnFrom s x.2.1) (turnFrom s y.2.1)) stops with
      | (g, t, _) :: _ => (.ok ⟨e, g, s, t, about⟩ : Res Span)
      | [] => throw "a torus's face open round"
  if all.all fun e => (match e.edge.curve with | .circle _ b .. => a.parallel b | _ => false) then
    -- Circles about the axis: each at a turn round the tube.
    next true (← all.mapM fun (e : Coedge) => do
      match e.edge.curve with
      | .circle _ b _ _ r2 =>
        let rho ← rootOf "a torus's circle" r2
        return ((((rho - R) / r, height c a len e.edge.curve / r) : Surd × Surd),
          decide (go e = decide ((a.dot b).sign > 0)))
      | _ => throw "a line on a torus")
  else if all.all fun e => (match e.edge.curve with | .circle _ b .. => (a.dot b).isZero | _ => false) then
    -- Circles round the tube: each at a turn about the axis.
    let first := match all with
      | e :: _ => (match e.edge.curve with | .circle o .. => o - c | _ => a)
      | [] => a
    let side := a.cross first
    next false (all.map fun (e : Coedge) =>
      match e.edge.curve with
      | .circle o b .. =>
        let w := o - c
        let at_ : Surd × Surd := (w.dot first / (R * R), w.dot side / (R * R * len))
        -- (Up the outside of the tube the circle's own axis is against the way round.)
        (at_, decide (go e = decide ((b.dot (a.cross w)).sign > 0)))
      | _ => ((1, 0), true))
  else throw "a torus's face between circles of two kinds is not measured"

/-- What a face comes to in closed form, or why it has none. -/
def exact (f : Face) : Res Part := do
  if f.loops.any fun l => l.any fun e => match e.edge.curve with | .traced _ => true | _ => false then
    throw "a face with a traced edge is not measured"
  let all := f.loops.flatten
  let vs ← all.mapM Coedge.moment
  let vector : V3 Val := ⟨Val.sum (vs.map (·.x)), Val.sum (vs.map (·.y)), Val.sum (vs.map (·.z))⟩
  match f.surf with
  | .plane n d =>
    let len ← rootOf "a plane's normal" (n.dot n)
    let up := fun (v : V3 Val) => signed f.out (v.dot (V3.of (n.smul len.inv)))
    let outer ← f.loops.filterM fun l => do
      let v ← l.mapM Coedge.moment
      return (Val.sum (v.map up)).enclose.lo > 0
    return ⟨vector, up vector, 0, n.smul (d / n.dot n), outer.length⟩
  | .cyl c a r2 =>
    let r ← rootOf "a cylinder's radius" r2
    let len ← rootOf "a cylinder's axis" (a.dot a)
    let area := signed f.out (-(Val.ofSurd r * Val.sum (all.map (heightTurn c a len))))
    return ⟨vector, area, signed f.out (r * area), c, bands a f.loops false⟩
  | .cone c a k2 =>
    -- (Its normal leans back by one angle all over, so the vector area tells the area.)
    let sin ← rootOf "a cone's angle" (k2 / (1 + k2) * a.dot a)
    let area := signed f.out (-(vector.dot (V3.of (a.smul sin.inv))))
    return ⟨vector, area, 0, c, bands a f.loops true⟩
  | .quad c a p q s =>
    -- (x - c) · n dA = (ρ² - h ρρ') dh to a radian round, `ρ²` a square in `h`.
    let a2 := a.dot a
    let len ← rootOf "a quadric's axis" a2
    let whole := fun (h : Surd) =>
      -- ∫ p + q h + s h² - h (q / 2 + s h) dh
      p * h + q * h * h / 4
    let at_ ← all.mapM fun e => match e.edge.curve, e.edge.ends with
      | .circle o _ .., none => .ok (Val.ofSurd (whole (a.dot (o - c) / a2)) * turnAbout a e)
      | _, _ => throw "a quadric's face with corners is not measured"
    -- Where it comes to its axis: `low` and `high` the two heights.
    let (low, high) ← do
      if s.isZero then pure (-(p / q), -(p / q)) else
        let root := (q * q - 4 * p * s)
        if root.sign < 0 then pure (0, 0) else
          let root ← rootOf "a quadric's vertex" root
          let x := (-q - root) / (2 * s); let y := (-q + root) / (2 * s)
          pure (if (x - y).sign < 0 then (x, y) else (y, x))
    let turn := (Val.sum (all.map (turnAbout a)))
    -- (An edge with the face above it runs forward about the axis, seen from out of it: that
    -- face is closed above by a vertex, and one below its edge by one below.)
    let close ←
      if all.isEmpty then pure (whole high - whole low)
      else if turn.terms.isEmpty then pure (0 : Surd)
      else if (turn.enclose.lo > 0) = f.out then pure (whole (if s.sign > 0 then low else high))
      else pure (-(whole (if s.sign > 0 then high else low)))
    let round := 2 * Val.pi * Val.ofSurd close
    let about := Val.ofSurd len * (-(Val.sum at_) + signed f.out round)
    return ⟨vector, none, about, c, bands a f.loops true⟩
  | .tube c u w =>
    let a := u.cross w
    let len ← rootOf "an elliptic cylinder's axis" (a.dot a)
    -- (x - c) · n dA is |u × w| to a radian and a length.
    return ⟨vector, none, -(Val.ofSurd len * Val.sum (all.map (heightTurn c a len))), c, bands a f.loops false⟩
  | .egg c u v w =>
    if !all.isEmpty then throw "an ellipsoid's face with edges is not measured"
    let size := (u.cross v).dot w
    let size := if size.sign < 0 then -size else size
    return ⟨vector, none, signed f.out (Val.ofSurd (4 * size) * Val.pi), c, 1⟩
  | .saddle .. => throw "a saddle's face is not measured"
  | .sphere c r2 =>
    let r ← rootOf "a ball's radius" r2
    let whole := Val.ofSurd (4 * r2) * Val.pi
    if all.isEmpty then
      return ⟨vector, whole, signed f.out (r * whole), c, 1⟩
    -- On a ball: area = r² (2π - the edges' turning - the corners'), a loop at a time.
    let loops ← f.loops.mapM fun l => do
      let edges ← l.mapM fun e => do
        match e.edge.curve with
        | .circle _ a .. =>
          let len ← rootOf "an arc's axis" (a.dot a)
          return signed f.out (Val.ofSurd (r * height c a len e.edge.curve) * e.sweep)
        | _ => throw "a line on a ball"
      let corners ← (l.zip (l.drop 1 ++ l.take 1)).mapM fun (e, next) => do
        match e.ways, next.ways, e.ends with
        | some (_, i), some (o, _), some (_, p) =>
          let len ← rootOf "a corner on a ball" (i.dot i * o.dot o)
          let s := (i.cross o).dot (p - c) |>.sign
          let turn := Val.acos (i.dot o / len)
          if s = 0 && (i.dot o).sign < 0 then throw "a cusp on a ball"
          return signed (f.out = (s ≥ 0)) (r2 * turn)
        | _, _, _ => return 0
      return Val.ofSurd (2 * r2) * Val.pi - Val.sum edges - Val.sum corners
    -- The loops' own areas are the face's and whole balls more: so many are taken off.
    let sum := Val.sum loops
    let v := sum.enclose
    let w := whole.enclose
    let less := fun (k : Int) => sum - Val.ofSurd (Surd.ofRat k) * whole
    let k := (v.lo / (if v.lo < 0 then w.lo else w.hi)).floor
    let more := (v.hi / (if v.hi < 0 then w.hi else w.lo)).floor
    -- (Too near so many whole balls to tell: by what is left over them.)
    let over : Iv := if k = more then Iv.ofRat (-1) else (less more).enclose
    if over.hasZero then throw "a face on a ball too near nothing or the whole of it"
    let k := if over.lo > 0 then more else k
    let area := less k
    return ⟨vector, area, signed f.out (r * area), c, f.loops.length - k⟩
  | .torus c a R r =>
    let len ← rootOf "a torus's axis" (a.dot a)
    let ring := Val.ofSurd (2 * R * r) * Val.pi   -- the area to a radian round
    if all.isEmpty && (R - r).sign ≥ 0 then
      let area := 2 * Val.pi * ring
      return ⟨vector, area, signed f.out (Val.ofSurd (Surd.ofRat (3 / 2) * r) * area), c, 1⟩
    if all.any fun e => e.edge.ends.isSome then throw "a torus's face with corners is not measured"
    let spans ← ringSpans f
    if spans.all fun s => s.about then
      let parts := spans.map fun ⟨_, _, s, t, _⟩ =>
        let turn := Coedge.angle s t
        let ds := t.2 - s.2
        let d2 := t.2 * t.1 - s.2 * s.1
        let area := 2 * Val.pi * (Val.ofSurd (R * r) * turn + Val.ofSurd (r * r * ds))
        let about := 2 * Val.pi * (Val.ofSurd (r * (R * R + r * r) * ds + R * r * r * d2 / 2) +
          Val.ofSurd (Surd.ofRat (3 / 2) * R * r * r) * turn)
        (area, about)
      return ⟨vector, Val.sum (parts.map (·.1)), signed f.out (Val.sum (parts.map (·.2))), c, parts.length⟩
    else
      let area := ring * Val.sum (spans.map fun s => Coedge.angle s.start s.stop)
      return ⟨vector, area, signed f.out (Val.ofSurd (Surd.ofRat (3 / 2) * r) * area), c, spans.length⟩

/-- What a face comes to, in closed form where it has one; and whether any of it is known only nearly. -/
def measure (f : Face) : Res (Part × Bool) := do
  let real := fun (x : Float) => Val.ofSurd (Surd.ofRat (floatRat x))
  let near := fun (_ : Unit) => f.surf.near f.out (f.loops.map fun l => l.map fun c => (c.edge, c.fwd))
  match f.exact with
  | .ok p => return if p.area.isSome then (p, false) else match near () with
    | .ok (_, area, _) => ({ p with area := some (real area) }, true)
    | .error _ => (p, false)
  | .error why =>
    let (v, area, about, parts) ← (near ()).mapError fun _ => why
    return (⟨⟨real v.x, real v.y, real v.z⟩, some (real area), real about, f.surf.centre, parts⟩, true)

end Face

structure Report where
  volume : Val
  area : Option Val
  /-- Faces by kind of surface. -/
  faces : List (String × Int)
  edges : Nat
  vertices : Nat
  closed : Bool
  /-- Whether a face's measures are known only nearly, from floating point. -/
  near : Bool

def Brep.measure (b : Brep) : Res Report := do
  let faces ← b.faces
  let found ← faces.mapM fun f => do return (f.surf.kind, ← f.measure)
  let parts := found.map fun (k, p, _) => (k, p)
  let third := fun (p : Face.Part) =>
    Val.ofSurd (Surd.ofRat (1 / 3)) * ((V3.of p.centre).dot p.vector + p.about)
  let kinds := ["plane", "cylinder", "cone", "sphere", "torus", "quadric", "elliptic cylinder", "ellipsoid"].filterMap fun k =>
    let n : Int := (parts.filter (·.1 = k)).foldl (fun n p => n + p.2.parts) 0
    if n = 0 then none else some (k, n)
  return ⟨Val.sum (parts.map fun p => third p.2), (parts.mapM fun (p : String × Face.Part) => p.2.area).map Val.sum, kinds,
    b.edges.length, (b.vertices faces).length, b.closed, found.any (·.2.2)⟩

/-- A recipe's measures. -/
def Solid.report (s : Solid) : Res Report := do (← Brep.make s).measure

/-- Solids brought together. Those that share volume are one. Those that share only area, touching, are one
too if `merge`, and else stay bodies of their own, each with a face there. Those that share less, an edge or a
point, are never one: they are bodies of their own either way. (Within one recipe, its boundary tells that.) -/
def Solid.unite (l : List Solid) (merge : Bool := true) : Res (List Solid) := do
  let join := fun (l : List Solid) => match l with | a :: rest => [rest.foldl (· ∪ ·) a] | [] => []
  if merge then return join l
  let meets ← (Brep.pairs l.zipIdx).filterMapM fun ((a, i), (b, j)) => do
    let c ← Brep.make (a ∩ b)
    return if c.edges.isEmpty && c.whole.isEmpty then none else some (i, j)
  let groups := shells l.length (l.zipIdx.map fun (_, i) =>
    (i, meets.zipIdx.filterMap fun ((a, b), k) => if a = i || b = i then some k else none))
  return groups.flatMap fun g => join (g.filterMap (l[·]?))

end LeanKernel
