/-
Solids bounded by sheets of any kind.

Where a boundary is none of the surfaces the exact kernel knows, a solid is given by two things:
whether a point is in it, and sheets its boundary is on, each a map of the unit square. Every
curve two sheets share is followed, and cut where a third passes it. A piece of one bounds a face
where the solid is on one side of the sheet just left of it and not just right. So the rule is the
exact kernel's (`Brep`), but all in floating point: nothing here is exact, and nothing proved.

Sheets join along their borders: two with one border in common share an edge. A crossing is
looked for from each pair of small patches whose boxes meet, so one smaller than a patch can be
missed, and two sheets that touch without crossing are refused or missed.
-/
import LeanKernel.Step
import LeanKernel.Fit
import LeanKernel.Knit
namespace LeanKernel.Net

open scoped FloatConst

/-- What a sheet is written as: splines, if it is none of the plain surfaces. -/
inductive Form where
  | spline
  | plane (o z : Pt)
  | cyl (o z : Pt) (r : Float)
  /-- the radius at `o`, and how it grows along `z` -/
  | cone (o z : Pt) (r k : Float)
  | ball (o : Pt) (r : Float)
  | ring (o z : Pt) (R r : Float)
deriving Inhabited, Repr

/-- A surface moved by a rigid motion. -/
def Form.map (f : Form) (move : Pt → Pt) : Form :=
  let way := fun (o z : Pt) => (move (o + z) - move o).unit
  match f with
  | .spline => .spline
  | .plane o z => .plane (move o) (way o z)
  | .cyl o z r => .cyl (move o) (way o z) r
  | .cone o z r k => .cone (move o) (way o z) r k
  | .ball o r => .ball (move o) r
  | .ring o z R r => .ring (move o) (way o z) R r

/-- The way out of a plain surface as STEP has it: round by up its own numbers. On the inner part of a ring that goes
through its own axis (`R` below zero) that is into the tube, as it is there from the far side of the axis. -/
def Form.normal (f : Form) (p : Pt) : Option Pt := match f with
  | .spline => none
  | .plane _ z => some z
  | .cyl o z _ => let w := p - o; some (w - z.smul (w.dot z)).unit
  | .cone o z r k => let w := p - o; let h := w.dot z
    some ((w - z.smul h).unit.smul (if r + k * h < 0 then -1 else 1) - z.smul k).unit
  | .ball o _ => some (p - o).unit
  | .ring o z R _ => let w := p - o; let e := (w - z.smul (w.dot z)).unit
    some ((w - e.smul R).unit.smul (if R < 0 then -1 else 1))

/-- A cone by the half of it that a place is on. -/
def Form.half (f : Form) (p : Pt) : Form := match f with
  | .cone o z r k => let h := (p - o).dot z; if r + k * h < 0 then .cone (o + z.smul h) z (-(r + k * h)) (-k) else f
  | _ => f

/-- How far a place is from a plain surface; of none, from nothing. -/
def Form.off (f : Form) (p : Pt) : Float :=
  let split := fun (o z : Pt) => let w := p - o; let h := w.dot z; ((w - z.smul h).len, h)
  match f with
  | .spline => 1e300
  | .plane o z => ((p - o).dot z).abs
  | .cyl o z r => ((split o z).1 - r).abs
  -- (Both halves of it.)
  | .cone o z r k => let (d, h) := split o z; (d - (r + k * h).abs).abs / (1 + k * k).sqrt
  | .ball o r => ((p - o).len - r).abs
  | .ring o z R r => let (d, h) := split o z; (((d - R) * (d - R) + h * h).sqrt - r).abs

/-- The circle through three places, as its middle, its axis, about which they go round to the left, and its radius;
none if they are within `tol` of straight. -/
def circleOf (p q s : Pt) (tol : Float) : Option (Pt × Pt × Float) :=
  let a := q - p; let b := s - p; let n := a.cross b
  if n.len ≤ tol * max a.len b.len then none else
    let w := ((b.smul (a.dot a) - a.smul (b.dot b)).cross n).smul (0.5 / (n.dot n))
    some (p + w, n.unit, w.len)

/-- A place of a sheet, and how fast it goes there by each of its numbers. -/
structure Jet where
  p : Pt
  u : Pt
  v : Pt

/-- The three of them told at once, for a map that has a quicker way to than to be asked all about the place; and a larger sheet it is
a part of, to be written as that: one that comes to a point where its two ways are one can not be gone about on from there. -/
class Jets (f : Float → Float → Pt) where
  told : Option (Float → Float → Jet) := none
  wide : Option (Float → Float → Pt) := none
instance (priority := low) {f : Float → Float → Pt} : Jets f := {}

/-- A sheet: a map of the unit square. -/
structure Skin where
  at_ : Float → Float → Pt
  form : Form := .spline
  [jets : Jets at_]
instance : Inhabited Skin := ⟨⟨fun _ _ => default, .spline⟩⟩

/-- What a smooth curve comes to at 0, told from it at `h`, `2h`, … `n h`: where the one polynomial of degree less than `n`
through those goes. Each counts by a binomial, in turn for and against: the `n`th difference of that polynomial is zero. -/
def limit (n : Nat) (h : Float) (f : Float → Pt) : Pt := Id.run do
  let mut sum : Pt := ⟨0, 0, 0⟩
  let mut w := 1.0
  for i in [1:n + 1] do
    w := -w * (n + 1 - i).toFloat / i.toFloat
    sum := sum - (f (i.toFloat * h)).smul w
  return sum

def Skin.jet (s : Skin) (u v : Float) : Jet := match s.jets.told with
  | some f => f u v
  | none =>
    let h := 1e-5
    ⟨s.at_ u v, (s.at_ (u + h) v - s.at_ (u - h) v).smul (0.5 / h), (s.at_ u (v + h) - s.at_ u (v - h)).smul (0.5 / h)⟩
def Skin.rates (s : Skin) (u v : Float) : Pt × Pt := let j := s.jet u v; (j.u, j.v)
/-- Square to a sheet, by its own form if it is a plain one; at a tip, what it comes to there. -/
def Skin.normal (s : Skin) (u v : Float) (j : Jet := s.jet u v) : Pt :=
  let (a, b) := (j.u, j.v)
  let n := a.cross b
  let n := if n.dot n > 1e-18 * (a.dot a) * (a.dot a) + 1e-18 * (b.dot b) * (b.dot b) then n else
    limit 4 2e-3 fun h => let (a, b) := s.rates (u + (0.5 - u) * h) (v + (0.5 - v) * h); (a.cross b).unit
  match s.form.normal (s.at_ u v) with
  | some w => if (w.dot n).abs > 0.5 * n.len then w.smul (if w.dot n < 0 then -n.len else n.len) else n
  | none => n

/-- A sheet moved along its normals. -/
def Skin.moved (s : Skin) (d : Float) : Skin :=
  -- (A flat one goes one way all over, which its plane has exactly.)
  if let .plane o z := s.form then
    let w := z.smul (if z.dot (s.normal 0.5 0.5) < 0 then -d else d)
    ⟨fun u v => s.at_ u v + w, .plane (o + w) z⟩
  else
  let square := fun (u v : Float) =>
    -- (Over longer steps and to the fourth power of them: what is made of this is followed closely.)
    let h := 1e-3
    let rate := fun (f : Float → Pt) => (f h - f (-h)).smul 8 - (f (2 * h) - f (-2 * h))
    let a := rate fun t => s.at_ (u + t) v; let b := rate fun t => s.at_ u (v + t)
    (a.cross b, a.dot a + b.dot b)
  let way := fun (u v : Float) =>
    let (n, k) := square u v
    let in_ := fun (h : Float) => (square (u + (0.5 - u) * h) (v + (0.5 - v) * h)).1
    if n.len > 0.02 * k || n.len > 0.05 * (in_ 0.16).len then n.unit else
      -- (By a tip, where one of its ways comes to nothing, from eight places further in, where it is well told.)
      (limit 8 0.02 fun h => (in_ h).unit).unit
  ⟨fun u v => s.at_ u v + (way u v).smul d, .spline⟩

/-- What the sheets of a solid are to it. -/
inductive Made where
  /-- they cover its boundary, and may be more than that -/
  | over
  /-- its boundary as they are, whole, each joined to others all round -/
  | whole
  /-- they cover it from one to the other of the last two, flat ones from one axis, a wedge of which `n` go round that:
  all of it is that part so many times. (Whatever else is made of it is so no more, and has not all its sheets then.) -/
  | part (n : Nat)
/-- (Told by whether they are it whole.) -/
instance : Coe Bool Made := ⟨fun b => if b then .whole else .over⟩
def Made.isWhole : Made → Bool
  | .whole => true
  | _ => false

/-- A solid: below zero within it, and the sheets its boundary is on. -/
structure Shape where
  skins : Array Skin
  side : Pt → Float
  plain : Made := .over
instance : Inhabited Shape := ⟨⟨#[], fun _ => 1, .over⟩⟩

def lower (a b : Pt) : Pt := ⟨min a.x b.x, min a.y b.y, min a.z b.z⟩
def upper (a b : Pt) : Pt := ⟨max a.x b.x, max a.y b.y, max a.z b.z⟩
@[inline] def meets (alo ahi blo bhi : Pt) : Bool :=
  alo.x ≤ bhi.x && blo.x ≤ ahi.x && alo.y ≤ bhi.y && blo.y ≤ ahi.y && alo.z ≤ bhi.z && blo.z ≤ ahi.z

/-- The numbers of some points one after another: to read them makes nothing new, as to take a point out of a row of them does. -/
def floats (l : Array Pt) : FloatArray := l.foldl (fun (out : FloatArray) (p : Pt) => ((out.push p.x).push p.y).push p.z) FloatArray.empty

/-! ### What is near what -/

/-- How far a place is from a box. -/
def offBox (lo hi p : Pt) : Float := (p - upper lo (lower hi p)).len

/-- Boxes, each by its number, halved by where their middles are until few are left together, and each half with what it
lies in: so what meets one is found by looking only near it. -/
inductive Boxes where
  | few (l : Array (Nat × Pt × Pt))
  | halves (lo hi : Pt) (a b : Boxes)
deriving Inhabited

namespace Boxes
/-- Halved so many times at the most, across the way their middles are spread the widest. -/
def halved : Nat → Array (Nat × Pt × Pt) → Boxes
  | 0, l => .few l
  | n + 1, l =>
    if l.size ≤ 8 then .few l else
      let mid := fun (x : Nat × Pt × Pt) => x.2.1 + x.2.2
      let least := l.foldl (fun m x => lower m (mid x)) (mid l[0]!)
      let most := l.foldl (fun m x => upper m (mid x)) (mid l[0]!)
      let w := most - least
      let way : Pt → Float := if w.x ≥ w.y && w.x ≥ w.z then Pt.x else if w.y ≥ w.z then Pt.y else Pt.z
      let m := (way least + way most) / 2
      let (a, b) := l.partition fun x => way (mid x) < m
      if a.isEmpty || b.isEmpty then .few l else
        .halves (l.foldl (fun m x => lower m x.2.1) l[0]!.2.1) (l.foldl (fun m x => upper m x.2.2) l[0]!.2.2) (halved n a) (halved n b)

/-- (One that is no box, its numbers none, meets nothing.) -/
def of (l : Array (Pt × Pt)) : Boxes :=
  halved 48 ((l.mapIdx fun i x => (i, x.1, x.2)).filter fun x => meets x.2.1 x.2.2 x.2.1 x.2.2)
def ofPlaces (l : Array Pt) : Boxes := of (l.map fun p => (p, p))

def gather (lo hi : Pt) : Boxes → Array Nat → Array Nat
  | .few l, out => l.foldl (fun out x => if meets x.2.1 x.2.2 lo hi then out.push x.1 else out) out
  | .halves c d a b, out => if meets c d lo hi then gather lo hi b (gather lo hi a out) else out

/-- The numbers of those that meet a box, rising. -/
def meeting (t : Boxes) (lo hi : Pt) : Array Nat := (gather lo hi t #[]).qsort (· < ·)
/-- Of those that come within so much of a place each way. -/
def about (t : Boxes) (p : Pt) (near : Float) : Array Nat :=
  let g : Pt := ⟨near, near, near⟩
  t.meeting (p - g) (p + g)

def off (p : Pt) : Boxes → Float
  | .few l => l.foldl (fun (m : Float) x => min m (offBox x.2.1 x.2.2 p)) 1e300
  | .halves lo hi _ _ => offBox lo hi p
/-- How far the nearest of them is from a place, by how far each is, if that is less than `best`. (None is asked that has its
box further off than another is.) -/
def nearest (p : Pt) (far : Nat → Float) : Boxes → Float → Float
  | .few l, best => l.foldl (fun (best : Float) x => if offBox x.2.1 x.2.2 p ≥ best then best else
      let d := far x.1; if d < best then d else best) best
  | .halves lo hi a b, best => if offBox lo hi p ≥ best then best else
      if off p a ≤ off p b then nearest p far b (nearest p far a best) else nearest p far a (nearest p far b best)
end Boxes

namespace Shape
def union (a b : Shape) : Shape := ⟨a.skins ++ b.skins, fun p => min (a.side p) (b.side p), false⟩
/-- Those of some sheets that come near the box others are in, and those far from it that are within what the others bound:
this may go on without end, as a half space does, and have them on it whole. -/
def nearTo (l others : Array Skin) (in_ : Pt → Bool) : Array Skin := Id.run do
  let box := fun (s : Skin) => Id.run do
    let mut lo := s.at_ 0 0; let mut hi := lo; let mut step := 0.0
    for i in [0:17] do
      for j in [0:17] do
        let p := s.at_ (i.real / 16) (j.real / 16)
        if j > 0 then step := max step (p - s.at_ (i.real / 16) ((j - 1).real / 16)).len
        if i > 0 then step := max step (p - s.at_ ((i - 1).real / 16) (j.real / 16)).len
        lo := lower lo p; hi := upper hi p
    let g : Pt := ⟨step, step, step⟩
    return (lo - g, hi + g)
  let some first := others[0]? | return l
  let own : Array (Pt × Pt) := (l.map fun s => Task.spawn fun _ => box s).map Task.get
  let mut lo : Pt := (box first).1; let mut hi : Pt := (box first).2
  for s in others do
    -- (That box only grows: once all come near it, the rest of the others change nothing.)
    if own.all fun x => meets x.1 x.2 lo hi then return l
    let x : Pt × Pt := box s
    lo := lower lo x.1; hi := upper hi x.2
  return (Array.range l.size).filterMap fun i =>
    let x := own[i]!; if meets x.1 x.2 lo hi || in_ (l[i]!.at_ 0.5 0.5) then some l[i]! else none
/-- The sheets of one that may bound what is in another too. -/
def shares (a b : Shape) : Array Skin := nearTo a.skins b.skins fun p => b.side p < 0
def inter (a b : Shape) : Shape := ⟨shares a b ++ shares b a, fun p => max (a.side p) (b.side p), false⟩
def diff (a b : Shape) : Shape := ⟨a.skins ++ shares b a, fun p => max (a.side p) (-(b.side p)), false⟩
/-- A body less many others at once: what its own sheets lie in is told once for all of them. (Outside it already,
no other is asked.) -/
def less (a : Shape) (l : Array Shape) : Shape :=
  ⟨a.skins ++ nearTo (l.flatMap (·.skins)) a.skins (fun p => a.side p < 0), fun p => Id.run do
    let mut d := a.side p
    for b in l do
      if d > 0 then return d
      d := max d (-(b.side p))
    return d, false⟩
/-- Many bodies as one. (Within one of them already, no other is asked.) -/
def unite (l : Array Shape) : Shape :=
  ⟨l.flatMap (·.skins), fun p => Id.run do
    let mut d := 1e300
    for b in l do
      if d < 0 then return d
      d := min d (b.side p)
    return d, false⟩
instance : Union Shape := ⟨union⟩
instance : Inter Shape := ⟨inter⟩
instance : SDiff Shape := ⟨diff⟩
end Shape

/-! ### Roots -/

def worst (f : Array Float) : Float := f.foldl (fun m x => if x.abs > m then x.abs else if x.isNaN then 1e300 else m) 0

/-- Where as many functions as numbers are all zero, from near there. None where it goes farther
off than `reach`. (Their rates are taken over `h`: more than that what is known less well needs.) -/
def root (f : Array Float → Array Float) (x0 : Array Float) (reach : Float) (tol : Float) (h : Float := 1e-6) :
    Option (Array Float) := Id.run do
  let n := x0.size
  let mut x := x0
  let mut y := f x
  let mut jac : Array (Array Float) := #[]
  let mut was := 1e300
  for step in [0:24] do
    let off := worst y
    if off < tol * 1e-3 then return some x
    if off < tol && off ≥ was * 0.5 then return some x
    -- (The same rates are kept as long as they serve.)
    if step = 0 || off > was * 0.1 then
      let cols := (Array.range n).map fun i =>
        let a := f (x.set! i (x[i]! + h)); let b := f (x.set! i (x[i]! - h))
        a.zipWith (fun p q => (p - q) / (2 * h)) b
      jac := (Array.range n).map fun r => cols.map (·[r]!)
    was := off
    let some d := solve (jac.zipWith (fun r y => r.push (-y)) y) | return none
    x := x.zipWith (· + ·) d
    let mut far := 0.0
    for i in [0:n] do far := max far (x[i]! - x0[i]!).abs
    if !(far ≤ reach) then return none
    y := f x
  return if worst y < tol then some x else none

/-! ### Curves -/

/-- A point of a curve: where, which way, and at what numbers of each sheet it is on. -/
structure Knot where
  p : Pt
  way : Pt
  par : Array Float
deriving Inhabited

structure Strand where
  owners : Array Nat
  knots : Array Knot
  /-- which of them are corners -/
  nodes : Array Nat := #[]
  /-- between two, so far on from the first -/
  on : Knot → Knot → Float → Option Knot
  /-- between two, where the curve passes a sheet, from a place near there -/
  pass : Knot → Knot → Float → Skin → Float → Float → Option (Knot × Float × Float)
  /-- the sheets it passes, each with where, and the numbers there -/
  hits : Array (Nat × Knot × Float × Float) := #[]
  /-- those by a corner it has already -/
  near : Array (Nat × Knot × Float × Float) := #[]
  /-- and those at that corner itself -/
  tips : Array (Nat × Knot × Float × Float) := #[]
instance : Inhabited Strand := ⟨⟨#[], #[], #[], fun _ _ _ => none, fun _ _ _ _ _ _ => none, #[], #[], #[]⟩⟩

/-- What some knots lie in. -/
def boxOf (l : Array Knot) : Pt × Pt := l.foldl (fun (a, b) k => (lower a k.p, upper b k.p)) (l[0]!.p, l[0]!.p)
/-- What the curve through them lies in, which between two goes no further past them than they are apart, and `more`. -/
def reachOf (l : Array Knot) (more : Float) : Pt × Pt :=
  let r := (Array.range (l.size - 1)).foldl (fun m i => max m (l[i + 1]!.p - l[i]!.p).len) 0 + more
  let g : Pt := ⟨r, r, r⟩; let (a, b) := boxOf l
  (a - g, b + g)

/-- A small part of a sheet, for finding places. -/
structure Patch where
  u : Float
  v : Float
  p : Pt
  lo : Pt
  hi : Pt
  /-- square to it across its corners -/
  n : Pt
  /-- from how far below to how far above the plane through `p` it goes -/
  low : Float
  high : Float
  /-- its corners and the middles of its sides -/
  q : Array Pt
  /-- whether its two ways run near along each other, or turn over, at a corner -/
  folds : Bool
  /-- what tells how far along its two ways a place is from its middle, 1 from side to side, each with how far a place of it
  or of one next to it may be: half as far again as its own border is, where that bulges -/
  ways : Array (Pt × Float)
deriving Inhabited

/-- A sheet cut in `nu` by `nv` patches. -/
structure Grid where
  nu : Nat
  nv : Nat
  cells : Array Patch
  lo : Pt
  hi : Pt
  /-- what is near what of its patches, worked out once it is asked for -/
  tree : Thunk Boxes
  /-- of a flat one of four straight sides its corners, one after another round it; else none -/
  corners : Array Pt
  /-- which way is square to each patch at its middle, the same -/
  square : Thunk (Array Pt)
deriving Inhabited

/-- The angle between two ways. -/
def angleOf (a b : Pt) : Float := Float.atan2 (a.cross b).len (a.dot b)

def Skin.grid (s : Skin) (fine : Float) : Grid := Id.run do
  -- As many as keep each within `fine`, or turning little.
  -- (How much a line turns is told by places on it near enough that it turns little from one to the next: where it turns
  -- much it is looked at by more, as it may turn back between two and be seen to turn far less than it does.)
  let count := fun (f : Float → Float → Pt) => Id.run do
    let mut most := 0.0; let mut bend := 0.0
    for j in [0:5] do
      let v := j.real / 4
      let mut ts := (Array.range 25).map fun i => i.real / 24
      let mut l := ts.map (f · v)
      for _ in [0:4] do
        let sharp := (Array.range l.size).map fun i => i > 0 && i + 1 < l.size &&
          angleOf (l[i + 1]! - l[i]!) (l[i]! - l[i - 1]!) > 0.25
        if !sharp.any id then break
        let mut ts' : Array Float := #[ts[0]!]; let mut l' := #[l[0]!]
        for i in [1:ts.size] do
          if sharp[i - 1]! || sharp[i]! then let t := (ts[i - 1]! + ts[i]!) / 2; ts' := ts'.push t; l' := l'.push (f t v)
          ts' := ts'.push ts[i]!; l' := l'.push l[i]!
        ts := ts'; l := l'
      let mut len := 0.0; let mut turn := 0.0
      for i in [1:l.size] do
        len := len + (l[i]! - l[i - 1]!).len
        -- (By the angle, not its sine: one that turns back where it folds turns most.)
        if i > 1 then turn := turn + angleOf (l[i]! - l[i - 1]!) (l[i - 1]! - l[i - 2]!)
      most := max most len; bend := max bend turn
    let n := max (most / fine) (bend * 5)
    return max 4 (min 64 (n.ceil.toUInt64.toNat))
  let nu := count s.at_
  let nv := count fun v u => s.at_ u v
  let pts := (Array.range (2 * nu + 1)).map fun i => (Array.range (2 * nv + 1)).map fun j =>
    s.at_ (i.real / (2 * nu).real) (j.real / (2 * nv).real)
  let mut cells : Array Patch := #[]
  let big : Pt := ⟨1e300, 1e300, 1e300⟩
  let mut lo := big; let mut hi := -big
  for i in [0:nu] do
    for j in [0:nv] do
      let mut a := big; let mut b := -big
      for k in [0:3] do
        for l in [0:3] do
          let p := (pts[2 * i + k]!)[2 * j + l]!
          a := lower a p; b := upper b p
      -- (What bulges between.)
      let m := (pts[2 * i + 1]!)[2 * j + 1]!
      let c := (((pts[2 * i]!)[2 * j]! + (pts[2 * i + 2]!)[2 * j + 2]!).smul 0.5 - m).len +
        (((pts[2 * i]!)[2 * j + 2]! + (pts[2 * i + 2]!)[2 * j]!).smul 0.5 - m).len
      let g : Pt := ⟨c * 0.5 + 1e-9, c * 0.5 + 1e-9, c * 0.5 + 1e-9⟩
      a := a - g; b := b + g
      lo := lower lo a; hi := upper hi b
      let at_ := fun (k l : Nat) => (pts[2 * i + k]!)[2 * j + l]!
      let q := #[at_ 0 0, at_ 1 0, at_ 2 0, at_ 0 1, at_ 2 1, at_ 0 2, at_ 1 2, at_ 2 2]
      let n := ((at_ 2 2 - at_ 0 0).cross (at_ 0 2 - at_ 2 0)).unit
      let mut low := 0.0; let mut high := 0.0
      for p in q do let h := (p - m).dot n; low := min low h; high := max high h
      let more := (high - low) * 0.3 + 1e-9
      let folds := #[(0, 0), (0, 2), (2, 0), (2, 2)].any fun (k, l) =>
        let su := (at_ 1 l - at_ k l).smul (1 - k.toFloat); let sv := (at_ k 1 - at_ k l).smul (1 - l.toFloat)
        (su.cross sv).dot n < 0.1 * su.len * sv.len
      let ways : Array (Pt × Float) :=
        let x := q[4]! - q[3]!; let y := q[6]! - q[1]!; let z := x.cross y; let k := 1 / z.dot z
        #[(y.cross z).smul k, (z.cross x).smul k].map fun (w : Pt) =>
          (w, q.foldl (fun (far : Float) (p : Pt) => max far ((p - m).dot w).abs) 0.8 * 1.5)
      cells := cells.push ⟨(i.real + 0.5) / nu.real, (j.real + 0.5) / nv.real, m, a, b, n, low - more, high + more, q, folds, ways⟩
  let all := cells; let size := (hi - lo).len
  let corners : Array Pt := if !(s.form matches .plane ..) then #[] else
    let first := pts[0]!; let last := pts[2 * nu]!
    let q := #[first[0]!, last[0]!, last[2 * nv]!, first[2 * nv]!]
    let straight := #[pts.map (·[0]!), last, pts.map (·[2 * nv]!), first].all fun (l : Array Pt) =>
      let way := (l.back! - l[0]!).unit; l.all fun (p : Pt) => ((p - l[0]!).cross way).len < 1e-9 * size
    let n := (q[1]! - q[0]!).cross (q[3]! - q[0]!)
    let round := (Array.range 4).all fun (i : Nat) =>
      ((q[(i + 1) % 4]! - q[i]!).cross (q[(i + 2) % 4]! - q[(i + 1) % 4]!)).dot n > 1e-12 * n.dot n
    if straight && round then q else #[]
  return ⟨nu, nv, all, lo, hi, Thunk.mk fun _ => .of (all.map fun (c : Patch) => (c.lo, c.hi)), corners,
    Thunk.mk fun _ => all.map fun (c : Patch) => (s.normal c.u c.v).unit⟩

/-- The middle of the line two flat ones have in common, by their corners, if that is longer than `least`. -/
def inCommon (a b : Array Pt) (least : Float) : Option Pt := Id.run do
  let square := fun (q : Array Pt) => ((q[1]! - q[0]!).cross (q[3]! - q[0]!)).unit
  let n := square a; let m := square b
  if (n.cross m).len < 1e-4 then return none
  let w := (n.cross m).unit; let d := w.cross n
  let o := a[0]! + d.smul ((b[0]! - a[0]!).dot m / d.dot m)
  -- (What each side leaves of the line through a place of both planes.)
  let mut lo := -1e300; let mut hi := 1e300
  for (q, z) in #[(a, n), (b, m)] do
    for i in [0:4] do
      let into := z.cross (q[(i + 1) % 4]! - q[i]!)
      let x := (o - q[i]!).dot into; let goes := w.dot into
      let along := goes.abs < 1e-12 * into.len
      if along && x < 0 then return none
      if !along && goes > 0 then lo := max lo (-x / goes)
      if !along && goes < 0 then hi := min hi (-x / goes)
  return if hi - lo > least then some (o + w.smul ((lo + hi) / 2)) else none

def sheetsOf (grids : Array Grid) : Boxes := .of (grids.map fun g => (g.lo, g.hi))

/-- Whether a place over a patch may be on that, and not only on one further on: a long patch aslant lies in a box much
larger than itself. (Where it folds its ways do not tell.) -/
def Patch.holds (c : Patch) (p : Pt) : Bool :=
  c.folds || c.ways.all fun ((w, far) : Pt × Float) => !(((p - c.p).dot w).abs > far)

/-- From which numbers of a patch the foot of a place over it is looked for: its middle's, and where it folds those of the
nearest of its places as well. (Two ways that run near along each other tell little as far off as its middle is.) -/
def Grid.starts (g : Grid) (c : Patch) (p : Pt) : Array (Float × Float) :=
  if !c.folds then #[(c.u, c.v)] else
    let k := (Array.range c.q.size).foldl (fun (m i : Nat) => if (c.q[i]! - p).len < (c.q[m]! - p).len then i else m) 0
    let (i, j) := (#[(-1, -1), (0, -1), (1, -1), (-1, 0), (1, 0), (-1, 1), (0, 1), (1, 1)] : Array (Float × Float))[k]!
    #[(c.u, c.v), (c.u + 0.5 * i / g.nu.real, c.v + 0.5 * j / g.nv.real)]

/-- Whether a patch, or one next to it, may reach the layer another is in, and there that one or one next to it. -/
def Patch.reaches (c d : Patch) : Bool := Id.run do
  let mut lo := (c.p - d.p).dot d.n; let mut hi := lo
  for p in c.q do let h := (p - d.p).dot d.n; lo := min lo h; hi := max hi h
  let more := (c.high - c.low) * 0.5
  if !(lo - more ≤ d.high && hi + more ≥ d.low) then return false
  if c.folds || d.folds then return true
  for (w, far) in d.ways do
    let mut least := (c.p - d.p).dot w; let mut most := least
    for p in c.q do let h := (p - d.p).dot w; least := min least h; most := max most h
    let wide := (most - least) * 0.5
    if least - wide > far || most + wide < -far then return false
  return true

def both (a b : Skin) (x : Array Float) : Pt := a.at_ x[0]! x[1]! - b.at_ x[2]! x[3]!

/-- The way two sheets cross at numbers of each; of no length where they touch. -/
def wayAt (a b : Skin) (x : Array Float) : Pt :=
  let n := (a.normal x[0]! x[1]!).unit; let m := (b.normal x[2]! x[3]!).unit
  n.cross m

/-- The point of both sheets in a plane across the curve: at each step, where their two planes
and that one meet. -/
def onBoth (a b : Skin) (x : Array Float) (m w : Pt) (reach tol : Float) : Option (Array Float) := Id.run do
  let u0 := x[0]!; let v0 := x[1]!; let s0 := x[2]!; let t0 := x[3]!
  let mut u := u0; let mut v := v0; let mut s := s0; let mut t := t0
  let mut was := 1e300
  for _ in [0:16] do
    let ⟨p, au, av⟩ := a.jet u v; let ⟨q, bs, bt⟩ := b.jet s t
    let off := max (p - q).len ((p - m).dot w).abs
    if off < tol * 1e-3 || (off < tol && off ≥ was * 0.5) then return some #[u, v, s, t]
    was := off
    let n := au.cross av; let k := bs.cross bt
    -- The place `p + d` with `d` square to `n`, on the other's plane and the one across.
    let e := (q - p).dot k; let f := (m - p).dot w
    let det := n.dot (k.cross w)
    let d := ((w.cross n).smul e + (n.cross k).smul f).smul (1 / det)
    let g := p + d - q
    let nn := n.dot n; let kk := k.dot k
    let du := (d.cross av).dot n / nn; let dv := (au.cross d).dot n / nn
    let ds := (g.cross bt).dot k / kk; let dt := (bs.cross g).dot k / kk
    u := u + du; v := v + dv; s := s + ds; t := t + dt
    if !((u - u0).abs ≤ reach && (v - v0).abs ≤ reach && (s - s0).abs ≤ reach && (t - t0).abs ≤ reach) then return none
  let p := a.at_ u v
  return if (p - b.at_ s t).len < tol && ((p - m).dot w).abs < tol then some #[u, v, s, t] else none

def knotOf (a b : Skin) (x : Array Float) (near : Pt) : Knot :=
  let w := wayAt a b x
  let w := if w.len < 1e-7 then near.unit else w.unit
  ⟨a.at_ x[0]! x[1]!, if w.dot near < 0 then -w else w, x⟩

/-- A step along a sheet, in its numbers. -/
def Jet.step (j : Jet) (d : Pt) : Float × Float :=
  let n := j.u.cross j.v; let k := 1 / (n.dot n)
  ((d.cross j.v).dot n * k, (j.u.cross d).dot n * k)
def Skin.step (s : Skin) (u v : Float) (d : Pt) : Float × Float := (s.jet u v).step d

/-- The numbers of the point of a sheet nearest a place, from some near there. -/
def Skin.foot (s : Skin) (p : Pt) (u v : Float) : Float × Float := Id.run do
  let mut u := u; let mut v := v; let mut was := 1e300
  for _ in [0:40] do
    let j := s.jet u v
    let (a, b) := j.step (p - j.p)
    if !(a.abs + b.abs < 1e3) then return (u, v)
    let k := min 1 (0.1 / (max a.abs b.abs + 1e-300))
    let x := max 0 (min 1 (u + k * a)); let y := max 0 (min 1 (v + k * b))
    let much := (x - u).abs + (y - v).abs
    u := x; v := y
    -- (As near as it comes, also where the numbers hold no more, or a border it would go on past holds it.)
    if a.abs + b.abs < 1e-14 || (much < 1e-12 && much ≥ was * 0.5) then break
    was := much
  return (u, v)

/-- The place of a plain surface nearest another. -/
def Form.under (f : Form) (p : Pt) : Option Pt := do
  let n ← (f.half p).normal p
  return p - match f.half p with
    | .spline => ⟨0, 0, 0⟩
    | .plane o _ => n.smul ((p - o).dot n)
    | .cyl o z r => let w := p - o; n.smul ((w - z.smul (w.dot z)).len - r)
    | .cone o z r k => let w := p - o; let h := w.dot z; n.smul (((w - z.smul h).len - (r + k * h)) / (1 + k * k).sqrt)
    | .ball o r => n.smul ((p - o).len - r)
    | .ring o z R r => let w := p - o; let h := w.dot z; let d := (w - z.smul h).len - R
      n.smul ((d * d + h * h).sqrt * (if R < 0 then -1 else 1) - r * (if R < 0 then -1 else 1))

/-- The same from a place however far off: on the sheet by way of what is so far from it all along, whose rates are the sheet's with as
much more as it bends, so that one further off than it bends round is found as well. -/
def Skin.under (s : Skin) (p : Pt) (u v : Float) : Float × Float := Id.run do
  if let some q := s.form.under p then return s.foot q u v
  let mut u := u; let mut v := v; let mut was := 1e300; let mut bent : Pt × Pt := default; let mut bends := false
  for _ in [0:20] do
    let j := s.jet u v; let n := (s.normal u v j).unit; let far := (p - j.p).dot n
    -- (How it bends is told where whole steps do not close in fast without, and is about the same from one to the next.)
    let h := 1e-4; let n' := fun (u v : Float) => (s.normal u v).unit
    if bends then bent := ((n' (u + h) v - n' (u - h) v).smul (0.5 / h), (n' u (v + h) - n' u (v - h)).smul (0.5 / h)); bends := false
    let (a, b) := ({ j with u := j.u + bent.1.smul far, v := j.v + bent.2.smul far } : Jet).step (p - j.p - n.smul far)
    if !(a.abs + b.abs < 1e3) then break
    let k := min 1 (0.5 / (max a.abs b.abs + 1e-300))
    let x := max 0 (min 1 (u + k * a)); let y := max 0 (min 1 (v + k * b))
    let much := (x - u).abs + (y - v).abs
    u := x; v := y
    -- (As near as it comes, also where the numbers hold no more, or a border it would go on past holds it.)
    if much < 1e-11 || (much < 1e-9 && much ≥ 0.5 * was) then return (u, v)
    bends := k == 1 && much > 0.03 * was
    was := much
  return s.foot p u v

/-- Whether a number of a sheet is one of its borders', or next to it. -/
def rim (t : Float) : Bool := t.abs < 1e-4 || (t - 1).abs < 1e-4

/-- Whether a border of one of two sheets lies on the other as well about a place: all along one of its own, where that
only parts them, or else within it, the two looking one way there, where they touch. (Looked at beside the place: at it
a sheet that folds there looks no way at all.) -/
def lies (a b : Skin) (x : Array Float) (side : Nat) (edge size : Float) (parts : Bool) : Bool :=
  let (s, t, u, v, f, g) := if side < 2 then (a, b, x[0]!, x[1]!, x[2]!, x[3]!) else (b, a, x[2]!, x[3]!, x[0]!, x[1]!)
  #[0.06, -0.06].any fun d =>
    let (u, v) := if side % 2 = 0 then (edge, v + d) else (u + d, edge)
    let p := s.at_ u v
    -- (Found from beside the place on that one too.)
    #[(0, 0), (d, 0), (-d, 0), (0, d), (0, -d)].any fun (i, j) =>
      let (f, g) := t.foot p (max 0 (min 1 (f + i))) (max 0 (min 1 (g + j)))
      (min (min f (1 - f)) (min g (1 - g)) < 1e-3) == parts && (t.at_ f g - p).len < size * 1e-8 &&
        (parts || ((s.normal u v).unit.cross (t.normal f g).unit).len < 1e-5)

/-- What a sheet that stands for a slower one is held to it by, for a shape of size one. -/
def held : Float := 1e-9

/-- Whether places one after another, from one near some numbers of a sheet, are all on it as far as a sheet is held: then
nothing tells one of them from another as where it is passed. The numbers of the last. (Or all on a line of it, by `foot`.) -/
def Skin.keeps (s : Skin) (l : Array Pt) (u v size : Float) (foot : Pt → Float → Float → Float × Float := s.foot) :
    Option (Float × Float) :=
  l.foldlM (init := (u, v)) fun (u, v) p =>
    let (u, v) := foot p u v
    if (s.at_ u v - p).len < 2 * held * size then some (u, v) else none

/-- Where two sheets are one, as far as they are held, from where a curve of theirs ends on to a corner of either that is
ahead of it, it ends at that corner: the nearest. (One, not only along a line they share: they look one way there, and half
way on to the corner.) -/
def atCorner (a b : Skin) (n : Knot) (size : Float) : Knot := Id.run do
  let mut best := n; let mut near := 1e300
  if (wayAt a b n.par).len > 1e-3 then return n
  for (one, two, i, j) in #[(a, b, 0, 2), (b, a, 2, 0)] do
    let (x, y) := (n.par[i]!, n.par[i + 1]!)
    for (u, v) in #[(0.0, 0.0), (0, 1), (1, 0), (1, 1)] do
      let p := one.at_ u v; let far := (p - n.p).len
      if far < near && (p - n.p).dot n.way > -1e-9 * size then
        let way := (Array.range 8).map fun k => let t := (k + 1).real / 8; one.at_ (x + (u - x) * t) (y + (v - y) * t)
        let one_ := (two.keeps (way.extract 0 4) n.par[j]! n.par[j + 1]! size).any fun (f, g) =>
          ((one.normal ((x + u) / 2) ((y + v) / 2)).unit.cross (two.normal f g).unit).len ≤ 1e-3
        if let some (f, g) := if one_ then two.keeps way n.par[j]! n.par[j + 1]! size else none then
          best := { n with p, par := if i = 0 then #[u, v, f, g] else #[f, g, u, v] }; near := far
  return best

/-- The last of a curve that ends on a border both its sheets have, or along which they touch. They part there by so
little, the square of the way off it or so, that a common point is lost in how well each is known, and any place of the
border is one. So it is told by places well off that, and runs on as the polynomial through them. On a border both have
it ends at one place of that on either, which is told as well: where the sheet folds there, if it does. -/
structure Tail where
  side : Nat
  edge : Float
  /-- how far off the border the nearest of them is -/
  off : Float
  told : Array (Array Float)
  /-- how far off the border it ends: there it is told from it no more -/
  stop : Float := 0

/-- The numbers of both sheets on it, by the one that goes to the border. -/
def Tail.par (t : Tail) (x : Float) : Array Float := (Array.range 4).map fun j => Id.run do
  let mut q := t.told.map (·[j]!)
  for r in [1:q.size] do
    for i in [0:q.size - r] do
      let a := (t.told[i]!)[t.side]!; let b := (t.told[i + r]!)[t.side]!
      q := q.set! i (((b - x) * q[i]! + (x - a) * q[i + 1]!) / (b - a))
  return q[0]!

def Tail.knot (t : Tail) (a : Skin) (x : Float) (near : Pt) : Knot :=
  let at_ := fun (x : Float) => let f := t.par x; a.at_ f[0]! f[1]!
  let d := (if t.edge < 0.5 then 1e-3 else -1e-3) * t.off
  let w := at_ (x + d) - (if (x - t.edge).abs < d.abs then at_ x else at_ (x - d))
  ⟨at_ x, if w.dot near < 0 then -w.unit else w.unit, t.par x⟩

/-- Whether a place is on it. -/
def Tail.has (t : Tail) (k : Knot) : Bool :=
  let x := k.par[t.side]!
  (x - t.edge).abs < t.off * 1.000001 && worst ((k.par.extract 0 4).zipWith (· - ·) (t.par x)) < 1e-2

/-- Where it is so far from one place of it to another, by how far off the border: it may come there as the square of that. -/
def Tail.on (t : Tail) (a : Skin) (k l : Knot) (s : Float) : Knot :=
  let off := fun (k : Knot) => let x := k.par[t.side]!
    if t.edge < 0.5 then max x t.stop else min x (1 - t.stop)
  t.knot a (off k + (off l - off k) * s) (l.p - k.p)

/-- The number on a curve nearest a point, from one near there. -/
def nearest (f : Path) (p : Pt) (t : Float) : Float := Id.run do
  let mut x := t
  for _ in [0:30] do
    let h := 1e-6
    let d := (f (x + h) - f (x - h)).smul (0.5 / h)
    let g := 1e-4; let m := f x
    let bend := (f (x + g) + f (x - g) - m.smul 2).smul (1 / (g * g))
    -- (With how it bends, else from far outside a tight bend the steps grow.)
    let k := d.dot d; let k' := k - (p - m).dot bend
    let e := (p - m).dot d / (if k' > 0.05 * k then k' else k)
    if !e.isFinite then return x
    x := max 0 (min 1 (x + max (-0.1) (min 0.1 e)))
    if e.abs < 1e-14 then break
  return x

/-- A border of a sheet: the side it is at, `0` and `1` of the first number and then the second. -/
def Skin.border (s : Skin) (side : Nat) (t : Float) : Pt :=
  match side with | 0 => s.at_ 0 t | 1 => s.at_ 1 t | 2 => s.at_ t 0 | _ => s.at_ t 1

/-- Whether a border of a sheet is one point of it. -/
def Skin.isTip (s : Skin) (side : Nat) (size : Float) : Bool :=
  let p := s.border side 0
  (Array.range 4).all fun (i : Nat) => (s.border side ((i + 1).real / 4) - p).len < held * size

/-- The numbers of a place of a sheet, with a border's where it is on that as near as a sheet is held. (A sheet that folds along a
border runs off it slower than its numbers do: those found of a place on it may be well within.) -/
def Skin.atRim (s : Skin) (p : Pt) (u v size : Float) : Float × Float :=
  if rim u || rim v then (u, v) else
    let e := if u < 0.5 then 0.0 else 1.0; let g := if v < 0.5 then 0.0 else 1.0
    let a := nearest (fun (t : Float) => s.at_ e t) p v; let b := nearest (fun (t : Float) => s.at_ t g) p u
    if (s.at_ e a - p).len < 2 * held * size then (e, a) else if (s.at_ b g - p).len < 2 * held * size then (b, g) else (u, v)

/-- Where what is square to a sheet turns about along a border, next to a place: it folds there. -/
def folds (square : Float → Pt) (v : Float) : Option Float := Id.run do
  let mut lo := max 0 (v - 0.05); let mut hi := min 1 (v + 0.05)
  let way := square lo
  if way.dot (square hi) > 0 then return none
  for _ in [0:50] do
    let m := (lo + hi) / 2
    if way.dot (square m) > 0 then lo := m else hi := m
  return some ((lo + hi) / 2)

/-- Where along a border two sheets share they are side by side, the nearest to a place of that: at no other does one more
curve of theirs leave it. (`across` is how the one is inclined to the other, to one side or to the other.) None if they are
so all along it, or nowhere near. -/
def besideAt (across : Float → Float) (v : Float) : Option Float := Id.run do
  let n := 16
  let lo := max 0 (v - 0.05); let hi := min 1 (v + 0.05)
  let at_ := fun (i : Nat) => lo + (hi - lo) * i.real / n.real
  let l := (Array.range (n + 1)).map fun (i : Nat) => across (at_ i)
  if worst l < 1e-3 then return none
  let mut best : Option Float := none
  for i in [0:n] do
    -- (Of two that are as good as none the signs tell nothing.)
    if (l[i]! < 0 : Bool) == (l[i + 1]! < 0 : Bool) || max l[i]!.abs l[i + 1]!.abs < 1e-5 then continue
    let mut a := at_ i; let mut b := at_ (i + 1)
    for _ in [0:50] do
      let m := (a + b) / 2
      if (across m < 0 : Bool) == (l[i]! < 0 : Bool) then a := m else b := m
    let x := (a + b) / 2
    if best.all fun (y : Float) => (x - v).abs < (y - v).abs then best := some x
  return best

/-- Five places of a curve at so many times `e` off a border it comes to, after those of it in `out`; and those of these
that are further off. (Or off a line of the sheet within it, that way from there: up by 1 and down by -1.) -/
def tellAt (a b : Skin) (out : Array Knot) (first side : Nat) (edge e tol : Float)
    (into : Float := if edge < 0.5 then 1 else -1) : Option (Array (Array Float) × Array Knot) := do
  let off := fun (k : Knot) => (k.par[side]! - edge).abs
  let kept := (Array.range out.size).filterMap fun i => if i < first || off out[i]! > 5.0001 * e then some out[i]! else none
  let k := kept.back?.getD out[first]!
  let (da, db) := a.step k.par[0]! k.par[1]! k.way; let (dc, dd) := b.step k.par[2]! k.par[3]! k.way
  let way := #[da, db, dc, dd]
  let free := ((List.range 4).filter (· != side)).toArray
  let mut told : Array (Array Float) := #[]
  for j in [0:5] do
    let x := edge + into * e * (5 - j).toFloat
    -- (Between the knots it is between, or from the last along its way; then as those before go on.)
    let g := if let some (p, q) := if told.size < 2 then ((out.extract first out.size).zip (out.extract (first + 1) out.size)).find? fun (p, q) =>
          off p ≥ (x - edge).abs && off q ≤ (x - edge).abs else none then
        let s := (x - p.par[side]!) / (q.par[side]! - p.par[side]!)
        (p.par.extract 0 4).zipWith (fun p q => p + s * (q - p)) q.par
      else if told.size < 2 then
        let f := told.back?.getD k.par
        (f.extract 0 4).zipWith (fun f' d => f' + d * (x - f[side]!) / way[side]!) way
      else ({ side, edge, off := e, told } : Tail).par x
    let full := fun (z : Array Float) => free.zipIdx.foldl (init := g.set! side x) fun f (i, c) => f.set! i z[c]!
    let z ← root (fun z => let d := both a b (full z); #[d.x, d.y, d.z]) (free.map (g[·]!)) 0.1 tol
    guard (z.all fun c => -1e-7 < c && c < 1 + 1e-7)
    told := told.push (full z)
  return (told, kept)

/-- A curve brought to such a border: what of it is told, and the last of it. The nearer it is told from the less it bends
on the way, and the less is it known where it is: as near as where it ends is the least changed by one place fewer. -/
def tailed (a b : Skin) (out : Array Knot) (side : Nat) (edge tol : Float) (both_ : Option Nat := none)
    (into : Float := if edge < 0.5 then 1 else -1) : Option (Array Knot × Tail) := do
  let off := fun (k : Knot) => (k.par[side]! - edge).abs
  -- (From where on it only comes nearer.)
  let first := (List.range (out.size - 1)).foldr (init := out.size - 1) fun i n =>
    if n = i + 1 && off out[i]! > off out[n]! then i else n
  let all := off out[first]! / 5
  let far := min 0.03 all
  let mut best : Option (Float × Tail × Array Knot) := none
  let from_ := fun (e : Float) => (tellAt a b out first side edge e tol into).map fun (told, kept) =>
    let t : Tail := { side, edge, off := e, told }
    (worst ((t.par edge).zipWith (· - ·) ({ t with told := told.extract 1 5 }.par edge)), t, kept)
  for i in [0:7] do
    let e := far / (2 ^ i).toFloat
    if e < 1e-4 then break
    if let some x := from_ e then
      if x.1 < (best.map (·.1)).getD 1e300 then best := some x else break
  -- (Nearer the border than the sheets are held to, any place by it would do for one of the curve, and what is told is as
  -- good as none: beside where a sheet goes on through itself that is some way off in its numbers. Then from further off.)
  let parts := fun (x : Float × Tail × Array Knot) =>
    let (s, i) := if side < 2 then (a, 0) else (b, 2)
    let f := x.2.1.told.back!; let p := s.at_ f[i]! f[i + 1]!
    let line := fun (v : Float) => if side % 2 = 0 then s.at_ edge v else s.at_ v edge
    (line (nearest line p f[if side % 2 = 0 then i + 1 else i]!) - p).len > 2 * held * (tol * 1e11)
  if !best.any parts then
    let mut other : Option (Float × Tail × Array Knot) := none
    for i in [0:7] do
      let e := all / (2 ^ i).toFloat
      if e ≤ far then break
      if let some x := from_ e then
        if parts x && x.1 < (other.map (·.1)).getD 1e300 then other := some x
    best := other <|> best
  let (_, t0, kept) ← best
  let e := t0.off; let told := t0.told; let mut t := t0
  let way := (kept.back?.getD out[first]!).way
  -- (A border of the other that it comes to with this one: both have it.)
  let mut turns := false
  if let some i := both_ then
    let on := fun (v : Float) => if side = 0 then (edge, v) else (v, edge)
    -- (Next to a corner it is that.)
    let corner := fun (v : Float) => if v < 1e-3 then 0 else if v > 1 - 1e-3 then 1 else v
    let fold := folds (fun v => a.normal (on v).1 (on v).2) (t.par edge)[1 - side]!
    let g := t.par edge; let there := if g[i]! < 0.5 then 0.0 else 1.0
    let on' := fun (v : Float) => if i = 2 then (there, v) else (v, there)
    -- (What turns about fast may do so without a fold, and some way off where the curve ends: that is where the two are
    -- side by side, as they are at a fold too.)
    let across := fun (v : Float) =>
      let p := a.at_ (on v).1 (on v).2
      let w := on' (nearest (fun (w : Float) => b.at_ (on' w).1 (on' w).2) p g[5 - i]!)
      let x := max 0 (v - 1e-5); let y := min 1 (v + 1e-5)
      ((a.normal (on v).1 (on v).2).unit.cross (b.normal w.1 w.2).unit).dot (a.at_ (on y).1 (on y).2 - a.at_ (on x).1 (on x).2).unit
    let told_ := g[1 - side]!
    let ends := fold.map fun (f : Float) => (besideAt across told_).getD f
    let v := corner (ends.getD told_)
    turns := match fold, ends with
      | some f, some e => (f - e).abs < 1e-3
      | _, _ => false
    let p := a.at_ (on v).1 (on v).2
    let v' := corner (nearest (fun v => b.at_ (on' v).1 (on' v).2) p g[5 - i]!)
    if (b.at_ (on' v').1 (on' v').2 - p).len < tol * 1e3 then
      t := { t with told := told.push #[(on v).1, (on v).2, (on' v').1, (on' v').2] }
  let last := t.knot a edge way
  let par := last.par.map fun c => if c < 1e-5 then 0 else if c > 1 - 1e-5 then 1 else c
  let all := kept ++ told.map fun f => knotOf a b f way
  -- (Where the sheet folds no numbers are told by the place. But there the curve runs out along the border, the closer the
  -- nearer: it ends where they are one as far as a sheet is held, and the border goes on.)
  if let (true, some i) := (turns, both_) then
    let on := fun (j : Nat) (v : Float) => par.set! j v
    let put := fun (s : Skin) (j : Nat) (f : Array Float) => s.at_ f[j]! f[j + 1]!
    let mut x := e
    for _ in [0:30] do
      x := x / 2
      let k := t.knot a (if edge < 0.5 then x else 1 - x) way
      let v := nearest (fun v => put a 0 (on (1 - side) v)) k.p k.par[1 - side]!
      let f := on (1 - side) v; let p := put a 0 f
      if (p - k.p).len < tol * 1e11 * held then
        let f := f.set! (5 - i) (nearest (fun v => put b 2 (on (5 - i) v)) p k.par[5 - i]!)
        return (all.push ⟨p, k.way, f⟩, { t with stop := x })
  return (all.push { last with par, p := a.at_ par[0]! par[1]! }, t)

/-- Whether a number that goes from one place to another within a sheet's ends, with such rates over the step at either, is past
them in between. -/
def leavesBetween (x y rx ry : Float) : Bool := #[0.1, 0.25, 0.4, 0.5, 0.6, 0.75, 0.9].any fun (t : Float) =>
  let s := 1 - t
  let z := x * (s * s * (1 + 2 * t)) + y * (t * t * (3 - 2 * t)) + t * s * (s * rx - t * ry)
  z < -1e-7 || z > 1 + 1e-7

/-- The curve two sheets share, followed from a point to a border or round to where it began. -/
def follow (a b : Skin) (x0 : Array Float) (sign : Float) (size : Float) : Array Knot × Bool × Option Tail := Id.run do
  let tol := size * 1e-11
  let w0 := (wayAt a b x0).unit.smul sign
  let start : Knot := ⟨a.at_ x0[0]! x0[1]!, w0, x0⟩
  let mut out : Array Knot := #[start]
  let mut h := size / 100
  let mut gone := 0.0
  let mut most := (wayAt a b x0).len     -- the most the two cross at
  let mut asked := 0.0; let mut straight := false     -- the step that came to another curve, and whether it goes over it
  for _ in [0:6000] do
    let k := out.back!
    let x := k.par
    let (da, db) := a.step x[0]! x[1]! k.way
    let (dc, dd) := b.step x[2]! x[3]! k.way
    -- (No step is much longer than a narrow sheet is wide.)
    h := min h (max (1.5 / (worst #[da, db, dc, dd] + 1e-300)) (size * 1e-6))
    let next := #[x[0]! + h * da, x[1]! + h * db, x[2]! + h * dc, x[3]! + h * dd]
    let reach := 0.2 + 3 * h * worst #[da, db, dc, dd]
    let got := onBoth a b next (k.p + k.way.smul h) k.way reach tol
    let mut ok := false
    if h < size * 1e-8 then return (out, false, none)
    match got with
    | none => h := h / 2
    | some y =>
      -- (A border they share is on both all along, and no crossing: one that comes to it ends there.)
      let edge := fun (y : Array Float) (i : Nat) => if y[i]! < 0.5 then 0.0 else 1.0
      let other := fun (y : Array Float) => #[2, 3].find? fun i => rim y[i]!
      let shared := fun (y : Array Float) => if !(rim y[0]! || rim y[1]!) || !(rim y[2]! || rim y[3]!) then none else
        #[0, 1].find? fun i => rim y[i]! && lies a b y i (edge y i) size true
      if out.size > 1 then
        if let some i := shared y then
          if let some (l, t) := tailed a b out i (edge y i) tol (other y) then return (l, false, some t)
          h := h / 2; continue
      let outside := fun (y : Array Float) => (List.range 4).filter fun i => y[i]! < 0 || y[i]! > 1
      let over := outside y
      let n := knotOf a b y k.way
      let turn := n.way.dot k.way
      -- (Of two curves side by side each has the sheets the other way about: where they change it is on the next one,
      -- or, if they do by however short a step, where two curves cross, and it goes straight on over that.)
      let next_ := !straight && over.isEmpty && ((wayAt a b x).dot k.way) * ((wayAt a b y).dot n.way) < 0
      if next_ && asked == 0 then asked := h
      if next_ && h ≤ size * 1e-5 then h := asked; straight := true
      else if turn < 0.98 || ((n.p - k.p).unit.dot k.way) < 0.99 || next_ then h := h / 2
      -- (Nor does it leave a sheet and come back in one step.)
      else if over.isEmpty && (let (ea, eb) := a.step y[0]! y[1]! n.way; let (ec, ed) := b.step y[2]! y[3]! n.way
          let r := #[da, db, dc, dd]; let q := #[ea, eb, ec, ed]
          (List.range 4).any fun (i : Nat) => leavesBetween x[i]! y[i]! (h * r[i]!) (h * q[i]!)) then h := h / 2
      else if over.isEmpty then
        -- Round?
        let d := start.p - k.p
        let along := d.dot k.way
        if gone > 3 * h && out.size > 3 && along > 0 && along ≤ h * 1.0001 && d.len < 1.5 * h &&
            (d - k.way.smul along).len < 0.2 * h && start.way.dot n.way > 0.9 then
          let close := (List.range 4).all fun i => (x0[i]! - x[i]!).abs < 0.25
          if close then return (out.push { start with way := start.way }, true, none)
        let cross := (wayAt a b y).len
        most := max most cross
        if most > 1e-3 && cross < min 4e-3 (0.03 * most) then
          let off := fun (y : Array Float) (i : Nat) => min y[i]! (1 - y[i]!)
          -- (On its way there, not along it.)
          if let some i := (List.range 4).find? fun i =>
              off y i < 0.02 && off x i - off y i > 0.05 * worst (y.zipWith (· - ·) x) && lies a b y i (edge y i) size false then
            if let some (l, t) := tailed a b (out.push n) i (edge y i) tol then return (l, false, some t)
            h := h / 2; continue
        out := out.push n; gone := gone + h; ok := true; asked := 0; straight := false
        if turn > 0.998 then h := min (h * 1.6) (size / 20)
      else
        -- The border it comes to first.
        let mut best : Option (Knot × Float) := none; let mut side := 0
        for i in over do
          let edge := if y[i]! < 0 then 0.0 else 1.0
          let free := (List.range 4).filter (· != i)
          let full := fun (z : Array Float) => Id.run do
            let mut f := x
            f := f.set! i edge
            for (j, c) in free.zipIdx do f := f.set! j z[c]!
            return f
          let t := (edge - x[i]!) / (y[i]! - x[i]!)
          let z0 := (free.map fun j => x[j]! + t * (y[j]! - x[j]!)).toArray
          match root (fun z => let d := both a b (full z); #[d.x, d.y, d.z]) z0 reach tol with
          | some z =>
            let f := full z
            let n := knotOf a b f k.way
            let along := (n.p - k.p).dot k.way
            -- (That it sets out from is not one it comes to: a curve shorter than the step ends there too.)
            let left := (x[i]! - edge).abs < 1e-9 && along < 1e-7 * size
            if z.all (fun c => c ≥ -1e-9 && c ≤ 1 + 1e-9) && along > -1e-7 * size && along < 1.5 * h && !left then
              if (best.map (·.2)).getD 1e300 > along then best := some ({ n with par := f.map fun c => max 0 (min 1 c) }, along); side := i
          | none => pure ()
        match best with
        | some (n, along) =>
          let edge := if y[side]! < 0 then 0.0 else 1.0
          let (f, g) := a.atRim n.p n.par[0]! n.par[1]! size; let (f', g') := b.atRim n.p n.par[2]! n.par[3]! size
          let par := #[f, g, f', g']
          -- (Where a whole border is the one point it comes to, no number along that is told by the place.)
          if let some i := (List.range 4).find? fun (i : Nat) =>
              rim par[i]! && (if i < 2 then a else b).isTip (i % 2 * 2 + if par[i]! < 0.5 then 0 else 1) size then
            if let some (l, t) := tailed a b out i (if par[i]! < 0.5 then 0 else 1) tol then return (l, false, some t)
          if let some i := shared par then
            if let some (l, t) := tailed a b out i (if par[i]! < 0.5 then 0 else 1) tol (other par) then return (l, false, some t)
            h := h / 2; continue
          if most > 1e-3 && lies a b n.par side edge size false then
            if let some (l, t) := tailed a b out side edge tol then return (l, false, some t)
            h := h / 2; continue
          -- (The last step turns no more than any other, where it is known which way it goes.)
          if (wayAt a b n.par).len > 1e-3 && n.way.dot k.way < 0.98 && h > size * 1e-6 then h := h / 2; continue
          let n := atCorner a b n size
          -- (Where they touch, what they are square to does not tell which way it goes: then it is as on the circle that
          -- goes the last way and comes by here.)
          let d := (n.p - k.p).unit; let way := d.smul (2 * d.dot k.way) - k.way
          let n := if (wayAt a b n.par).len ≤ 1e-3 && along > 1e-5 * size && n.way.dot way < 0.98 then { n with way } else n
          if along > 1e-7 * size || out.size = 1 then out := out.push n
          else out := out.pop.push n
          return (out, false, none)
        | none => h := h / 2
    if ok then continue
  return (out, false, none)

/-- Where a row of knots passes a point, nearly. -/
def holds (l : Array Knot) (p : Pt) (tol : Float) : Bool := Id.run do
  for i in [1:l.size] do
    let a := l[i - 1]!; let b := l[i]!
    let d := b.p - a.p
    let h := d.len
    let t := (p - a.p).dot d / (d.dot d)
    if t > -0.1 && t < 1.1 && (p - a.p).len < 1.2 * h + tol then
      let t := max 0 (min 1 t)
      let t2 := t * t; let t3 := t2 * t
      let q := a.p.smul (2 * t3 - 3 * t2 + 1) + a.way.smul (h * (t3 - 2 * t2 + t)) +
        b.p.smul (3 * t2 - 2 * t3) + b.way.smul (h * (t3 - t2))
      if (p - q).len < tol + 0.002 * h then return true
  return false

/-- The same by the curve itself, as it is between them. -/
def Strand.passes (s : Strand) (p : Pt) (tol : Float) : Bool :=
  (Array.range (s.knots.size - 1)).any fun i => Id.run do
    let a := s.knots[i]!; let b := s.knots[i + 1]!
    let d := b.p - a.p; let h := d.len
    if (p - a.p).len > 1.2 * h + tol then return false
    let mut t := 0.0; let mut q := a.p
    for _ in [0:12] do
      t := max 0 (min 1 (t + (p - q).dot d / (h * h + 1e-300)))
      let some k := s.on a b t | return false
      q := k.p
      if (p - q).len < tol then return true
    return false

/-- The cubic between two knots. -/
def cubic (a b : Knot) (t : Float) : Pt :=
  let l := (b.p - a.p).len; let s := 1 - t
  a.p.smul (s * s * (1 + 2 * t)) + b.p.smul (t * t * (3 - 2 * t)) + a.way.smul (l * t * s * s) - b.way.smul (l * t * t * s)

/-- Where two sheets touch, looked for from some numbers of theirs: one place on both as far as they are held, where they look
one way and part from there to one side along one way and to the other along another. So two curves of theirs run through
each other there. (Along a line they share or only touch in, or where they touch and part to one side, there are none.) -/
def forkAt (a b : Skin) (x0 : Array Float) (size : Float) : Option (Array Float) := do
  -- The nearest the two are there: the way from one to the other square to the first, and the two side by side.
  let x ← root (fun (x : Array Float) =>
    let (au, av) := a.rates x[0]! x[1]!; let (bs, bt) := b.rates x[2]! x[3]!
    let n := (au.cross av).unit; let d := both a b x
    #[n.dot bs.unit, n.dot bt.unit, d.dot au.unit / size, d.dot av.unit / size]) x0 0.2 1e-8
  guard (x.all fun (c : Float) => c > 1e-6 && c < 1 - 1e-6)
  guard ((both a b x).len < 2 * held * size)
  -- How the one turns from the other over a step along either of two ways: the second rates of how far they are apart.
  let n := (a.normal x[0]! x[1]!).unit; let m := (b.normal x[2]! x[3]!).unit
  let same : Float := if n.dot m < 0 then -1 else 1
  let e := (a.rates x[0]! x[1]!).1.unit; let f := n.cross e
  let turns := fun (w : Pt) =>
    let at_ := fun (h : Float) =>
      let (u, v) := a.step x[0]! x[1]! (w.smul h); let (s, t) := b.step x[2]! x[3]! (w.smul h)
      (a.normal (x[0]! + u) (x[1]! + v)).unit - (b.normal (x[2]! + s) (x[3]! + t)).unit.smul same
    at_ (1e-3 * size) - at_ (-1e-3 * size)
  let p := turns e; let q := turns f
  let (k, l, g, h) := (p.dot e, p.dot f, q.dot e, q.dot f)
  guard (k * h - l * g < -1e-4 * (k * k + l * l + g * g + h * h))
  return x

/-- The places where they touch so that a curve of theirs runs through, each with the knot it is at: where they come to
cross the other way about, or the flattest. -/
def forksOn (a b : Skin) (knots : Array Knot) (size : Float) : Array (Nat × Array Float) :=
  let cross := knots.map fun (k : Knot) => (wayAt a b k.par).dot k.way
  let most := worst cross
  (Array.range knots.size).filterMap fun (i : Nat) =>
    if i = 0 then none else
    let c := cross[i]!; let d := cross[i - 1]!
    if !(c * d < 0 || (i + 1 < knots.size && c.abs < 0.05 * most && c.abs ≤ d.abs && c.abs ≤ cross[i + 1]!.abs)) then none else
      (forkAt a b (if c.abs < d.abs then knots[i]! else knots[i - 1]!).par size).map fun (x : Array Float) => (i, x)

/-- How near the cubic between two knots comes to a place. -/
def stepOff (a b : Knot) (p : Pt) : Float := Id.run do
  let d := b.p - a.p
  let mut t := max 0 (min 1 ((p - a.p).dot d / (d.dot d + 1e-300)))
  for _ in [0:6] do t := max 0 (min 1 (t + (p - cubic a b t).dot d / (d.dot d + 1e-300)))
  return (p - cubic a b t).len

/-- The curves two sheets share, each with how its ends are told, parted where two of them run through each other: where the
sheets touch. How near that place a curve is found goes by the root of how well the sheets are known, and there it may
as well go over from the one to the other. So each part ends at the place itself, and is told there by places well off
it, as by a border. None if there is no such place. -/
def forked (a b : Skin) (l : Array (Array Knot × Array Tail)) (size : Float) : Option (Array (Array Knot × Array Tail)) := Id.run do
  let mut places : Array (Pt × Array Float × Float) := #[]
  for (knots, _) in l do
    for (_, x) in forksOn a b knots size do
      let p := a.at_ x[0]! x[1]!
      if places.any fun ((q, _, _) : Pt × Array Float × Float) => (q - p).len < size * 1e-5 then continue
      -- What is about it: no border a curve ends on.
      let far := l.foldl (init := size * 1e-3) fun (m : Float) ((knots, _) : Array Knot × Array Tail) =>
        #[knots[0]!, knots.back!].foldl (init := m) fun (m : Float) (k : Knot) => if k.par.any rim then min m (0.3 * (k.p - p).len) else m
      if far > size * 3e-5 then places := places.push (p, x, far)
  if places.isEmpty then return none
  -- A part that comes to such a place, ended there.
  let ended : Array Knot → Array Float → Option (Array Knot × Tail) := fun part x => do
    let k ← part.back?
    let p := a.at_ x[0]! x[1]!; let w := (p - k.p).unit
    let (da, db) := a.step k.par[0]! k.par[1]! w; let (dc, dd) := b.step k.par[2]! k.par[3]! w
    let d := #[da, db, dc, dd]
    let side := (Array.range 4).foldl (fun (m i : Nat) => if d[i]!.abs > d[m]!.abs then i else m) 0
    let (all, t) ← tailed a b part side x[side]! (size * 1e-11) none (if d[side]! > 0 then -1 else 1)
    let all := all.pop.push { all.back! with p, par := x }
    -- (What it sets out from is that as it was.)
    let all := if (all[0]!.p - part[0]!.p).len < size * 1e-8 then all.set! 0 part[0]! else all
    return (all, { t with told := t.told.push x })
  let back := fun (l : Array Knot) => l.reverse.map fun (k : Knot) => { k with way := -k.way }
  let mut out : Array (Array Knot × Array Tail) := #[]
  for (knots, tails) in l do
    -- The parts between, each with the places it begins and ends at.
    let at_ := (Array.range (knots.size - 1)).map fun (i : Nat) =>
      places.findIdx? fun ((p, _, far) : Pt × Array Float × Float) => stepOff knots[i]! knots[i + 1]! p < far
    let mut parts : Array (Array Knot × Option Nat × Option Nat) := #[]
    let mut from_ := 0; let mut begin_ : Option Nat := none
    for i in [0:at_.size] do
      if let some j := at_[i]! then
        if i = 0 || at_[i - 1]! != some j then parts := parts.push (knots.extract from_ (i + 1), begin_, some j)
        from_ := i + 1; begin_ := some j
    if parts.isEmpty then out := out.push (knots, tails); continue
    parts := parts.push (knots.extract from_ knots.size, begin_, none)
    -- (One that was begun or left off at the place itself has no part there.)
    parts := parts.filter fun ((part, i, j) : Array Knot × Option Nat × Option Nat) =>
      part.size > 1 || #[i, j].all fun (j : Option Nat) => j.all fun (j : Nat) => (part[0]!.p - places[j]!.1).len ≥ places[j]!.2.2
    let told : Option (Array (Array Knot × Array Tail)) := parts.mapM fun ((part, i, j) : Array Knot × Option Nat × Option Nat) => do
      let (part, tails) ← match j with
        | some j => (ended part places[j]!.2.1).map fun ((l, t) : Array Knot × Tail) => (l, tails.push t)
        | none => some (part, tails)
      match i with
        | some i => (ended (back part) places[i]!.2.1).map fun ((l, t) : Array Knot × Tail) => (back l, tails.push t)
        | none => some (part, tails)
    match told with
    | some l => out := out ++ l
    | none => out := out.push (knots, tails)
  return some out

/-- The curves two sheets share. -/
def crossing (ia ib : Nat) (a b : Skin) (ga gb : Grid) (size : Float)
    (starts tips : Array (Array Float)) : Array Strand := Id.run do
  let mut out : Array Strand := #[]
  let mut rows : Array (Array Knot × Array Tail) := #[]     -- of each its knots and its ends
  if !meets ga.lo ga.hi gb.lo gb.hi then return out
  let tol := size * 2e-12
  -- What is between two knots, so far on, by how the sheets' numbers go at either: a start for it, how far it may be from
  -- there, and whether a place may be it. (Two sheets that share a border go on into each other beyond it, all on both,
  -- and the curve may run right beside: it is within them, and between the two in their numbers as well.)
  let start := fun (k l : Knot) (t : Float) =>
    let far := l.par.zipWith (· - ·) k.par; let h := (l.p - k.p).len
    let goes := fun (q : Knot) =>
      let (da, db) := a.step q.par[0]! q.par[1]! q.way; let (dc, dd) := b.step q.par[2]! q.par[3]! q.way
      let r := #[da, db, dc, dd].map (· * h)
      if worst r < 3 * worst far then r else far
    let (r, q) := (goes k, goes l)
    let x := (Array.range 4).map fun i =>
      k.par[i]! + t * far[i]! + t * ((1 : Float) - t) * (((1 : Float) - t) * (r[i]! - far[i]!) - t * (q[i]! - far[i]!))
    (x, min 0.5 (0.5 * worst far + 1e-6))
  let within := fun (x : Array Float) => (x.extract 0 4).all fun c => -1e-7 < c && c < 1 + 1e-7
  let on := fun (tails : Array Tail) (k l : Knot) (t : Float) =>
    if let some e := tails.find? fun e => e.has k && e.has l then some (e.on a k l t) else
    let d := l.p - k.p; let (x, reach) := start k l t
    ((onBoth a b x (k.p.mix l.p t) d.unit reach tol).filter within).map fun x => knotOf a b x d
  let pass := fun (tails : Array Tail) (k l : Knot) (t : Float) (s : Skin) (u v : Float) =>
    if let some e := tails.find? fun e => e.has k && e.has l then
      (root (fun x => let f := e.par x[0]!; let d := a.at_ f[0]! f[1]! - s.at_ x[1]! x[2]!; #[d.x, d.y, d.z])
        #[(e.on a k l t).par[e.side]!, u, v] 0.5 tol).map fun x => (e.knot a x[0]! (l.p - k.p), x[1]!, x[2]!)
    else
    ((root (fun x => let p := a.at_ x[0]! x[1]!; let d := p - b.at_ x[2]! x[3]!; let e := p - s.at_ x[4]! x[5]!
      #[d.x, d.y, d.z, e.x, e.y, e.z]) ((start k l t).1 ++ #[u, v]) 0.5 tol).filter within).map fun x =>
        (knotOf a b (x.extract 0 4) (l.p - k.p), x[4]!, x[5]!)
  -- (Begun or ended beside a place where they touch, its ends tell little: two places well within it do. But where two
  -- curves run through each other it may go over from one to the other, and be new before that and not after: then two of
  -- each part between. By how long it is, not by its knots: those crowd at such a place, where all curves are as one.)
  let had := fun (out : Array Strand) (all : Array Knot) (tails : Array Tail) (near : Float) =>
    let far := (Array.range (all.size - 1)).foldl (init := #[(0 : Float)]) fun (l : Array Float) (i : Nat) =>
      l.push (l.back! + ((all[i + 1]!).p - (all[i]!).p).len)
    let long := far.back!
    let at_ := fun (x : Float) =>
      let i := ((Array.range (all.size - 1)).find? fun (i : Nat) => far[i + 1]! ≥ x).getD 0
      ((on tails all[i]! all[i + 1]! ((x - far[i]!) / (far[i + 1]! - far[i]! + 1e-300))).getD all[i]!).p
    let first := at_ (0.37 * long)
    if !out.any fun (s : Strand) => s.passes first near then false else
      let ends := #[(0 : Float)] ++ ((forksOn a b all size).map fun ((i, _) : Nat × Array Float) => far[i]!) ++ #[long]
      let parts := ((Array.range (ends.size - 1)).map fun (i : Nat) => (ends[i]!, ends[i + 1]!)).filter
        fun ((x, y) : Float × Float) => y - x > size * 1e-4
      (if parts.isEmpty then #[((0 : Float), long)] else parts).all fun ((x, y) : Float × Float) =>
        let inner := #[0.37, 0.61].map fun (t : Float) => at_ (x + t * (y - x))
        out.any fun (s : Strand) => inner.all fun (p : Pt) => s.passes p near
  let strand := fun (all : Array Knot) (tails : Array Tail) =>
    ({ owners := #[ia, ib], knots := all, nodes := #[0, all.size - 1], on := on tails, pass := pass tails } : Strand)
  -- From where one's border passes the other: every one with ends has them there.
  let begun : Array Strand → Array Float → Option (Array Knot × Array Tail) := fun out y => Id.run do
    let w := wayAt a b y
    if w.len < 1e-5 then return none
    -- (On a border of each they are side by side there, and the border is the curve: but for a corner where it leaves both.)
    let edge := fun (t : Float) => t < 1e-6 || t > 1 - 1e-6
    let one := edge y[0]! || edge y[1]!; let two := edge y[2]! || edge y[3]!
    let p := a.at_ y[0]! y[1]!
    if out.any fun s => (s.knots[0]!.p - p).len < size * 1e-6 || (s.knots.back!.p - p).len < size * 1e-6 then return none
    let slant := w.len; let w := w.unit
    let leaves := fun (s : Skin) (u v : Float) => let (x, z) := s.rates u v
      (!edge u || (w.cross z.unit).len > 1e-3) && (!edge v || (w.cross x.unit).len > 1e-3)
    if one == two && !(one && slant > 1e-3 && leaves a y[0]! y[1]! && leaves b y[2]! y[3]!) then return none
    let (da, db) := a.step y[0]! y[1]! w; let (dc, dd) := b.step y[2]! y[3]! w
    let d := #[da, db, dc, dd]
    -- (On a border as it is told above: a place of one is known no better, and from a hair inside it there is a way out.)
    let in_ := fun (sign : Float) => (List.range 4).all fun i =>
      !edge y[i]! || (if y[i]! < 0.5 then sign * d[i]! > 0 else sign * d[i]! < 0)
    let sign := if in_ 1 then 1.0 else if in_ (-1) then -1.0 else 0.0
    if sign == 0 then return none
    let (all, _, tail) := follow a b y sign size
    if all.size < 2 || (all.back!.p - p).len < size * 1e-6 && all.size < 4 || had out all tail.toArray (size * 1e-6) then return none
    return some (all, tail.toArray)
  for y in starts do
    if let some (all, tails) := begun out y then out := out.push (strand all tails); rows := rows.push (all, tails)
  -- From where to look for one: the numbers of both sheets, the place, its way, and how far from those it may be. Two flat ones cross
  -- in one line, from border to border: in the middle of it, if none was told of by those. Else by patches of the two.
  let seeds : Array (Array Float × Pt × Pt × Array Float) :=
    if ga.corners.size = 4 && gb.corners.size = 4 then
      match (if out.isEmpty then inCommon ga.corners gb.corners (size * 1e-6) else none) with
      | none => #[]
      | some m => let (u, v) := a.foot m 0.5 0.5; let (s, t) := b.foot m 0.5 0.5; #[(#[u, v, s, t], m, wayAt a b #[u, v, s, t], #[0.1, 0.1, 0.1, 0.1])]
    else
      let near := #[1 / ga.nu.real, 1 / ga.nv.real, 1 / gb.nu.real, 1 / gb.nv.real]
      (ga.tree.get.meeting gb.lo gb.hi).flatMap fun (i : Nat) =>
        let c := ga.cells[i]!
        (gb.tree.get.meeting c.lo c.hi).filterMap fun (k : Nat) =>
          let d := gb.cells[k]!
          if c.reaches d && d.reaches c then some (#[c.u, c.v, d.u, d.v], (c.p + d.p).smul 0.5, (ga.square.get[i]!).cross gb.square.get[k]!, near) else none
  for (x, m, w, near) in seeds do
    if w.len < 1e-9 then continue
    let some y := onBoth a b x m w.unit (3 * worst near) tol | continue
    if (Array.range 4).any fun (i : Nat) => (y[i]! - x[i]!).abs > near[i]! then continue
    -- (Where they share a border they are side by side.)
    if y.any fun t => t < 1e-6 || t > 1 - 1e-6 then continue
    let w := wayAt a b y
    if w.len < 1e-4 then continue
    let p := a.at_ y[0]! y[1]!
    if out.any fun s => holds s.knots p (size * 1e-6) then continue
    let (up, round, tail) := follow a b y 1 size
    let (all, tails) ← if round then pure (up, #[]) else
      let (down, _, tail') := follow a b y (-1) size
      pure ((down.reverse.pop.map fun k => { k with way := -k.way }) ++ up, tail.toArray ++ tail'.toArray)
    if all.size < 2 then continue
    if had out all tails (size * 1e-6) then continue
    out := out.push (strand all tails); rows := rows.push (all, tails)
  -- One may be too short for the patches to tell of it, and begin where the borders have a corner already.
  for y in tips do
    if let some (all, tails) := begun out y then out := out.push (strand all tails); rows := rows.push (all, tails)
  let some parts := forked a b rows size | return out
  -- (Two that went over into each other at such a place have parts that are one.)
  return parts.foldl (init := #[]) fun (out : Array Strand) ((all, tails) : Array Knot × Array Tail) =>
    if had out all tails (size * 1e-5) then out else out.push (strand all tails)

def borderPar (side : Nat) (t : Float) : Array Float :=
  match side with | 0 => #[0, t] | 1 => #[1, t] | 2 => #[t, 0] | _ => #[t, 1]

/-- A part of a sheet's border, with places along it. -/
structure Rim where
  skin : Nat
  side : Nat
  a : Float
  b : Float
  pts : Array Pt
deriving Inhabited

def Rim.at_ (r : Rim) (skins : Array Skin) (t : Float) : Pt := (skins[r.skin]!).border r.side (r.a + (r.b - r.a) * t)

/-- Every border, cut where another ends on it, so that two are the same all along or nowhere. -/
def rims (skins : Array Skin) (near : Float) : Array Rim := Id.run do
  let n := 32
  let make := fun (i side : Nat) (a b : Float) =>
    (⟨i, side, a, b, (Array.range (n + 1)).map fun k => (skins[i]!).border side (a + (b - a) * k.real / n.real)⟩ : Rim)
  let all := (skins.mapIdx fun i _ => Task.spawn fun _ => ((Array.range 4).map fun side => make i side 0 1).filter fun r =>
    -- (One that is a point is none.)
    r.pts.any fun p => (p - r.pts[0]!).len > 10 * near).flatMap Task.get
  -- Where they end, each place once.
  let tips := all.flatMap fun r => #[r.pts[0]!, r.pts[n]!]
  let boxes := Boxes.ofPlaces tips
  let mut first := Array.replicate tips.size false
  for i in [0:tips.size] do
    let p := tips[i]!
    if !(boxes.about p (2 * near)).any fun j => first[j]! && (p - tips[j]!).len < near then first := first.set! i true
  let ends := (Array.range tips.size).filterMap fun i => if first[i]! then some tips[i]! else none
  let boxes := Boxes.ofPlaces ends
  return (all.map fun r => Task.spawn fun _ => Id.run do
    let mut lo := r.pts[0]!; let mut hi := lo
    for p in r.pts do lo := lower lo p; hi := upper hi p
    let mut step := near
    for k in [1:n + 1] do step := max step (r.pts[k]! - r.pts[k - 1]!).len
    let g : Pt := ⟨step, step, step⟩
    let mut cuts : Array Float := #[]
    for i in boxes.meeting (lo - g) (hi + g) do
      let p := ends[i]!
      let mut best := 0; let mut far := 1e300
      for k in [0:n + 1] do
        let d := (r.pts[k]! - p).len
        if d < far then far := d; best := k
      if far > step then continue
      let t := nearest ((skins[r.skin]!).border r.side) p (best.real / n.real)
      let q := r.at_ skins t
      if (q - p).len < near && (q - r.pts[0]!).len > 2 * near && (q - r.pts[n]!).len > 2 * near then
        if !cuts.any fun x => (r.at_ skins x - q).len < 2 * near then cuts := cuts.push t
    if cuts.isEmpty then return #[r]
    let l := (#[0.0] ++ cuts ++ #[1.0]).qsort (· < ·)
    return (Array.range (l.size - 1)).map fun k => make r.skin r.side l[k]! l[k + 1]!).flatMap Task.get

/-- The borders of all sheets, those that are one curve as one. -/
def seams (skins : Array Skin) (size : Float) : Array Strand := Id.run do
  let near := size * 1e-7
  let todo := rims skins near
  let boxes := Boxes.ofPlaces (todo.map fun r => r.pts[0]!)
  let first := fun (r : Rim) => r.pts[0]!; let last := fun (r : Rim) => r.pts[32]!
  -- Of the borders after each those that are the same curve, each with its number at each number of that.
  let mates : Array (Task (Array (Nat × (Float → Float)))) := (Array.range todo.size).map fun a => Task.spawn fun _ =>
    let r := todo[a]!; let curve : Path := r.at_ skins
    -- (It begins where this begins or ends.)
    ((boxes.about (first r) (2 * near) ++ boxes.about (last r) (2 * near)).qsort (· < ·)).filterMap fun (b : Nat) => Id.run do
      if b ≤ a then return none
      let q := todo[b]!
      let fwd : Bool := (first q - first r).len < near && (last q - last r).len < near
      let back : Bool := (first q - last r).len < near && (last q - first r).len < near
      if !fwd && !back then return none
      let full := fun (t : Float) => q.a + (q.b - q.a) * t
      -- (One that begins where it ends can be either way.)
      let same := fun (flip : Bool) => (Array.range 9).all fun k => (q.pts[4 * if flip then 8 - k else k]! - r.pts[4 * k]!).len < near * 0.1
      if fwd && same false then return some (b, full)
      if back && same true then return some (b, fun t => full (1 - t))
      -- The same curve at other numbers.
      let other : Path := q.at_ skins
      let find := fun (flip : Bool) (t : Float) =>
        let p := curve t
        -- (From the place of its own nearest.)
        let x := Id.run do
          let mut best := if flip then 1 - t else t; let mut far := (other best - p).len
          for k in [0:33] do
            let d := (q.pts[k]! - p).len
            if d < 0.5 * far then far := d; best := k.real / 32
          return best
        nearest other p x
      for flip in [false, true] do
        if (if flip then back else fwd) then
          if (Array.range 9).all fun k => let t := k.real / 8; (other (find flip t) - curve t).len < near then
            return some (b, fun t => full (find flip t))
      return none
  let mut used := Array.replicate todo.size false
  let mut out : Array (Task Strand) := #[]
  for a in [0:todo.size] do
    if used[a]! then continue
    let r := todo[a]!
    let curve : Path := r.at_ skins
    let side := r.side
    -- Of each that shares it, the number at each of its own.
    let mut own : Array (Nat × Nat × (Float → Float)) := #[(r.skin, side, fun t => r.a + (r.b - r.a) * t)]
    for (b, f) in mates[a]!.get do
      if used[b]! then continue
      own := own.push (todo[b]!.skin, todo[b]!.side, f); used := used.set! b true
    let wide := r.b - r.a
    let knot := fun (t : Float) =>
      let h := 1e-5
      -- (From one side at an end, by three places: it may not go on past that.)
      let from_ := fun (h : Float) => (curve (t + h)).smul 4 - (curve t).smul 3 - curve (t + 2 * h)
      let way := if t < h then from_ h else if t > 1 - h then -(from_ (-h)) else curve (t + h) - curve (t - h)
      (⟨curve t, way.unit, own.foldl (fun acc (_, side, f) => acc ++ borderPar side (f t)) #[]⟩ : Knot)
    let num := fun (k : Knot) => ((if side < 2 then k.par[1]! else k.par[0]!) - r.a) / wide
    let on := fun (k l : Knot) (t : Float) => some (knot (num k + t * (num l - num k)))
    let pass := fun (k l : Knot) (t : Float) (s : Skin) (u v : Float) =>
      let t0 := num k + t * (num l - num k)
      (root (fun x => let d := curve x[0]! - s.at_ x[1]! x[2]!; #[d.x, d.y, d.z]) #[t0, u, v] 0.5 (size * 1e-10)).map
        fun x => (knot x[0]!, x[1]!, x[2]!)
    -- (Thick enough that none of it is passed over.)
    let owners := own.map (·.1)
    out := out.push (Task.spawn fun _ => { owners, knots := (Array.range 33).map fun k => knot (k.real / 32), nodes := #[0, 32], on, pass })
  return out.map Task.get

/-- A border that lies on a sheet it bounds not, all along, is one of its curves too. -/
def Strand.onto (s : Strand) (skins : Array Skin) (grids : Array Grid) (size : Float) (sheets : Boxes := sheetsOf grids) : Strand := Id.run do
  let near := size * 1e-7
  let mut s := s
  let n := s.knots.size - 1
  let l := #[n / 2, n / 3, 0, n, 1, n - 1, n / 5, 2 * n / 3, 4 * n / 5].map fun i => (s.knots[i]!).p
  for j in sheets.about l[0]! (2 * near) do
    if s.owners.contains j then continue
    let g := grids[j]!; let k := skins[j]!
    let pad : Pt := ⟨near, near, near⟩
    if !meets l[0]! l[0]! (g.lo - pad) (g.hi + pad) then continue
    let find : Pt → Option (Float × Float) := fun (p : Pt) => Id.run do
      for i in g.tree.get.about p near do
        let c := g.cells[i]!
        if c.holds p then
          for (f, h) in g.starts c p do
            let (u, v) := k.foot p f h
            if (k.at_ u v - p).len < near then return some (u, v)
      return none
    if !(l.all fun p => (find p).isSome) then continue
    let add := fun (x : Knot) => match find x.p with
      | some (u, v) => { x with par := x.par.push u |>.push v }
      | none => { x with par := x.par.push 0 |>.push 0 }
    let old := s
    s := { s with
      owners := s.owners.push j
      knots := s.knots.map add
      on := fun a b t => (old.on a b t).map add
      pass := fun a b t q u v => (old.pass a b t q u v).map fun (x, u, v) => (add x, u, v) }
  return s

/-- The cubic half way between two knots. -/
def midway (a b : Knot) : Pt :=
  (a.p + b.p).smul 0.5 + (a.way - b.way).smul ((b.p - a.p).len / 8)

/-- The numbers of the point of a sheet nearest a place, which may be some way `past` its borders: none once the place is seen
to be off it by more than `near`, being further off square to it than there is still to go along it; and looked for no more
once it would go on further past them for so many rounds one after another. -/
def Skin.footNear (s : Skin) (p : Pt) (u v near : Float) (past : Float := 0.5) (rounds : Nat := 40) : Option (Float × Float) := Id.run do
  let mut u := u; let mut v := v; let mut was := 1e300; let mut out : Nat := 0
  let stuck : Float → Float → Bool := fun x y => x == y && (y ≤ -past || y ≥ 1 + past)
  for _ in [0:40] do
    let ⟨o, x, y⟩ := s.jet u v
    let d := p - o
    let n := x.cross y; let q := 1 / (n.dot n)
    let a := (d.cross y).dot n * q; let b := (x.cross d).dot n * q
    if !(a.abs + b.abs < 1e3) then return some (u, v)
    let off := (d.dot n).abs * q.sqrt
    if off > near && off > (x.smul a + y.smul b).len then return none
    let k := min 1 (0.1 / (max a.abs b.abs + 1e-300))
    let x := max (-past) (min (1 + past) (u + k * a)); let y := max (-past) (min (1 + past) (v + k * b))
    let much := (x - u).abs + (y - v).abs
    out := if stuck u x || stuck v y then out + 1 else 0
    u := x; v := y
    if a.abs + b.abs < 1e-13 || (much < 1e-12 && much ≥ was * 0.5) || out ≥ rounds then break
    was := much
  return some (u, v)

/-- The same however far the place is off it. -/
def Skin.footOut (s : Skin) (p : Pt) (u v : Float) (past : Float := 0.5) (rounds : Nat := 40) : Float × Float :=
  (s.footNear p u v 1e300 past rounds).getD (u, v)

/-- A place of a step, so far along it, over a sheet: the numbers of its foot there, how far off it is and which way is square
to the sheet, if that is straight below it. -/
structure Below where
  t : Float
  u : Float
  v : Float
  h : Float
  z : Pt

/-- That of a place of its step from one knot to the next, the foot looked for from some numbers. -/
def Strand.below (s : Strand) (a b : Knot) (k : Skin) (t u v size : Float) : Option Below :=
  let m := if t == 0 then a else if t == 1 then b else (s.on a b t).getD a
  let (u, v) := k.footOut m.p u v 0.2 3  -- (One well past the borders is of no use.)
  let d := m.p - k.at_ u v; let z := k.normal u v; let h := d.dot z.unit
  if d.len < 1.001 * h.abs + 1e-9 * size then some ⟨t, u, v, h, z⟩ else none

/-- Where a step of it passes a sheet by how far off it is at places along it, each by its foot from some numbers: solved
from between two where that changes sides. Only a foot square below a place tells a side, and only of the layer it is on:
a sheet may fold there, so where the next place has none it is looked at on to where the layer ends. -/
def Strand.through (s : Strand) (a b : Knot) (k : Skin) (mid : Option Below) (u v size : Float) : Option (Knot × Float × Float) :=
  -- (Each from the foot of its middle, if it has one.)
  let (u, v) := match mid with | some m => (m.u, m.v) | none => (u, v)
  let between : Below → Below → Option (Knot × Float × Float) := fun (p q : Below) => do
    guard (p.h * q.h ≤ 0 && p.z.dot q.z > 0)
    let x := p.h / (p.h - q.h + 1e-300)
    let (m, f, g) ← s.pass a b (p.t + x * (q.t - p.t)) k (p.u + x * (q.u - p.u)) (p.v + x * (q.v - p.v))
    guard (f > -1e-8 && g > -1e-8 && f < 1 + 1e-8 && g < 1 + 1e-8)
    return (m, f, g)
  let on_ : Below → Float → Option (Knot × Float × Float) := fun (p : Below) (to : Float) => Id.run do
    let mut p := p; let mut to := to
    for _ in [0:6] do
      let t := (p.t + to) / 2
      match s.below a b k t p.u p.v size with
      | none => to := t
      | some q =>
        if let some r := between p q then return some r
        p := q
    return none
  -- (Too far below the middle of it for either end to come there.)
  if mid.any fun (m : Below) => m.h.abs > (b.p - a.p).len then none else
  -- (Below neither its middle nor an end there is none of the layer.)
  let first := s.below a b k 0 u v size; let last := s.below a b k 1 u v size
  if mid.isNone && first.isNone && last.isNone then none else
  let feet : Array (Option Below) := #[first] ++ ((#[1, 2, 3] : Array Nat).map fun (i : Nat) => s.below a b k (i.real / 8) u v size) ++ #[mid] ++
    ((#[5, 6, 7] : Array Nat).map fun (i : Nat) => s.below a b k (i.real / 8) u v size) ++ #[last]
  (Array.range 8).findSome? fun (i : Nat) =>
    match feet[i]!, feet[i + 1]! with
    | some p, some q => between p q
    | some p, none => on_ p ((i + 1).real / 8)
    | none, some q => on_ q (i.real / 8)
    | none, none => none

/-- The corner of it from which it is on a sheet all the way to a place in its step `i`: that is where it passes it. -/
def Strand.whence (s : Strand) (k : Skin) (i : Nat) (x : Knot) (u v size : Float)
    (foot : Pt → Float → Float → Float × Float := k.foot) : Option (Knot × Float × Float) :=
  #[(Array.range i).reverse, (Array.range (s.knots.size - i)).map (· + i)].findSome? fun (l : Array Nat) => do
    let m ← l.findIdx? s.nodes.contains
    let l := (l.extract 0 (m + 1)).map (s.knots[·]!)
    let half := ((s.on x l[0]! 0.5).getD x).p
    let (u, v) ← k.keeps (#[half] ++ l.map (·.p)) u v size foot
    return (l.back!, u, v)

/-- What curves may pass: the sheets, and the borders no other sheet has, the steps of each with what they lie in. -/
structure Passed where
  sheets : Boxes
  borders : Boxes
  steps : Array (Array (Knot × Knot × Pt × Pt))

def passedOf (grids : Array Grid) (lonely : Array Strand) : Passed where
  sheets := sheetsOf grids
  borders := .of (lonely.map fun f =>
    let (a, b) := boxOf f.knots; let r := (b - a).len * 0.5; let g : Pt := ⟨r, r, r⟩
    (a - g, b + g))
  steps := lonely.map fun f => (Array.range (f.knots.size - 1)).map fun m =>
    let x := f.knots[m]!; let y := f.knots[m + 1]!
    let w := (midway x y - (x.p + y.p).smul 0.5).len * 1.5
    let pad : Pt := ⟨w, w, w⟩
    (x, y, lower x.p y.p - pad, upper x.p y.p + pad)

/-- Cut where it passes any other sheet. -/
def Strand.cut (s : Strand) (skins : Array Skin) (grids : Array Grid) (size : Float) (lonely : Array Strand)
    (passed : Passed := passedOf grids lonely) : Strand := Id.run do
  let near := size * 1e-6
  let ends := s.nodes.map fun i => (s.knots[i]!).p
  -- For each step, the corners in it with how far along.
  let mut more : Array (Array (Float × Knot)) := Array.replicate s.knots.size #[]
  let mut seen := ends
  let mut hits := #[]
  let mut tips : Array (Nat × Knot × Float × Float) := #[]
  -- Over a border no other sheet has, which may run along a face it only touches, what passes is
  -- told by a fence that stands on it.
  let mut fenced : Array Nat := #[]
  let mut also := #[]
  -- What it and each of its steps lie within.
  let boxes := (Array.range s.knots.size).map fun i =>
    if i = 0 then (default, default, 0.0) else
      let a := s.knots[i - 1]!; let b := s.knots[i]!
      let bulge := (midway a b - (a.p + b.p).smul 0.5).len * 1.5 + near
      let r : Pt := ⟨bulge, bulge, bulge⟩
      (lower a.p b.p - r, upper a.p b.p + r, bulge)
  let whole := (boxes.extract 1 boxes.size).foldl (fun (a, b) (c, d, _) => (lower a c, upper b d)) (s.knots[0]!.p, s.knots[0]!.p)
  for m in passed.borders.meeting whole.1 whole.2 do
    let j := lonely[m]!.owners[0]!
    if s.owners.contains j then continue
    -- (Its own steps, those that may be met.)
    let theirs := passed.steps[m]!.filter fun (_, _, lo, hi) => meets whole.1 whole.2 lo hi
    if theirs.isEmpty then continue
    let k := skins[j]!
    for i in [1:s.knots.size] do
      let a := s.knots[i - 1]!; let b := s.knots[i]!
      let d := b.p - a.p; let h := d.len
      let (from_, to, r) := boxes[i]!
      for (x, y, lo, hi) in theirs do
        if !meets from_ to lo hi then continue
        -- The numbers of the sheet go evenly along its border.
        let at_ := fun (t : Float) => (x.par[0]! + t * (y.par[0]! - x.par[0]!), x.par[1]! + t * (y.par[1]! - x.par[1]!))
        let fence : Skin := ⟨fun t up => let (u, v) := at_ t; k.at_ u v + (k.normal u v).unit.smul (up * size), .spline⟩
        let n := (y.p - x.p).cross (k.normal x.par[0]! x.par[1]!).unit
        let dn := d.dot n
        if dn.abs < 1e-6 * h * n.len then continue
        let t := (x.p - a.p).dot n / dn
        if t < -0.5 || t > 1.5 then continue
        let t := max 0 (min 1 t)
        let e := y.p - x.p
        let t1 := max 0 (min 1 ((a.p + d.smul t - x.p).dot e / e.dot e))
        let some (z, t1, up) := s.pass a b t fence t1 0 | continue
        if t1 < -1e-8 || t1 > 1 + 1e-8 || up.abs > 1e-7 then continue
        let along := (z.p - a.p).dot d / (h * h)
        if along < -1e-6 || along > 1 + 1e-6 || (z.p - a.p - d.smul along).len > 2 * r then continue
        if seen.any fun p => (p - z.p).len < near then continue
        let (u, v) := at_ t1
        if !fenced.contains j then fenced := fenced.push j
        if let some (y, u, v) := s.whence k i z u v size then
          if !(hits ++ also).any fun (i, z, _, _) => i = j && (z.p - y.p).len < near then also := also.push (j, y, u, v)
          continue
        hits := hits.push (j, z, max 0 (min 1 u), max 0 (min 1 v))
        seen := seen.push z.p
        more := more.modify i (·.push (along, z))
  for j in passed.sheets.meeting whole.1 whole.2 do
    if s.owners.contains j then continue
    let g := grids[j]!; let k := skins[j]!
    -- (From one step to the next the foot below it moves as little as the step is long: looked for from where it was, by each patch.)
    let mut lastFoot : Array (Float × Float) := g.cells.map fun (c : Patch) => (c.u, c.v)
    for i in [1:s.knots.size] do
      let (lo, hi, bulge) := boxes[i]!
      if !meets lo hi g.lo g.hi then continue
      let a := s.knots[i - 1]!; let b := s.knots[i]!
      let d := b.p - a.p; let h := d.len
      -- The feet of its middle it was looked through from already: those of patches beside each other are one.
      let mut looked : Array (Float × Float) := #[]
      for m in g.tree.get.meeting lo hi do
        let c := g.cells[m]!
        -- (All of it to one side of the layer the patch is in.)
        let x := (a.p - c.p).dot c.n; let y := (b.p - c.p).dot c.n
        if min x y - bulge > c.high || max x y + bulge < c.low then continue
        -- Where the chord meets the patch's plane.
        let (su, sv) := k.rates c.u c.v
        let n := su.cross sv
        let dn := d.dot n
        let t := if dn.abs < 1e-9 * h * n.len then 0.5 else (c.p - a.p).dot n / dn
        -- (Less sure the more it goes along the patch, which leaves its plane by so much.)
        let slack := max c.low.abs c.high.abs * n.len / (dn.abs + 1e-300)
        if !c.folds && (t < -0.5 - slack || t > 1.5 + slack) then continue
        let q := a.p + d.smul (max 0 (min 1 t)) - c.p
        let nn := 1 / (n.dot n)
        let u := (q.cross sv).dot n * nn; let v := (su.cross q).dot n * nn
        let met := u.abs * g.nu.real < 1.2 && v.abs * g.nv.real < 1.2
        let from_ := fun (_ : Unit) => if met then s.pass a b (max 0 (min 1 t)) k (c.u + u) (c.v + v) else none
        -- (Where the patch's plane does not tell where, as by a fold, by its two ends being on either side.)
        let sure : Bool := met && t > -0.5 && t < 1.5
        -- (On the sheet and in this step.)
        let here := fun ((x, u, v) : Knot × Float × Float) =>
          let along := (x.p - a.p).dot d / (h * h)
          u ≥ -1e-8 && v ≥ -1e-8 && u ≤ 1 + 1e-8 && v ≤ 1 + 1e-8 && along ≥ -1e-6 && along ≤ 1 + 1e-6 &&
            (x.p - a.p - d.smul along).len ≤ 2 * bulge
        let first := if sure || !c.folds then from_ () else none
        -- (And by as much of the step as that is, it may be over the patch where its plane says it is beside it.)
        let part := min 1 slack
        let beside := !met && (u.abs - part * ((d.cross sv).dot n * nn).abs) * g.nu.real < 1.2 &&
          (v.abs - part * ((su.cross d).dot n * nn).abs) * g.nv.real < 1.2
        let mut found := if sure then first else first.filter here
        -- (Nor where looking from its plane went off to another place: the sheet may be passed twice.)
        if found.isNone && (c.folds || first.isSome || beside) then
          let (u0, v0) := lastFoot[m]!
          let mid := s.below a b k 0.5 u0 v0 size
          if let some x := mid then lastFoot := lastFoot.set! m (x.u, x.v)
          if !mid.any fun (x : Below) => looked.any fun ((f, g) : Float × Float) => (x.u - f).abs + (x.v - g).abs < 1e-7 then
            if let some x := mid then looked := looked.push (x.u, x.v)
            found := s.through a b k mid u0 v0 size
        if !sure && found.isNone && c.folds then found := from_ ()
        let some (x, u, v) := found.filter here | continue
        let along := (x.p - a.p).dot d / (h * h)
        -- (Where it only grazes the sheet the place is known the less.)
        let sin := (x.way.dot (k.normal u v).unit).abs
        if sin < 1e-2 && fenced.contains j then continue
        -- (One that runs along it passes it nowhere, though every place would do.)
        if sin < 1e-4 && #[a.p, b.p].all (fun q => let (u, v) := k.footOut q u v; (k.at_ u v - q).len < size * 1e-8) then continue
        let blur := min ((if sin < 1e-6 then 1e-3 else 1e-4) * size) (max near (size * 3e-8 / (sin + 1e-9)))
        if seen.any fun p => (p - x.p).len < blur then
          -- (By a corner that is there already: with one sheet's passing another's may begin all the same, also right at it
          -- where the two share a border.)
          if !(hits.any fun (i, y, _, _) => i = j && (y.p - x.p).len < blur) && !ends.any fun p => (p - x.p).len < size * 3e-8 then
            -- (From the corner itself, where the two are one place for all that is known: what only touches parts
            -- from it by half the way along times the sine, so a passing is known to twice what it is solved to over that.)
            let known := min blur (2e-10 * size / (sin + 1e-300))
            let (x, u, v) := ((s.nodes.map fun m => s.knots[m]!) ++ hits.map (·.2.1)).foldl (init := (x, u, v)) fun (z, u, v) y =>
              let (f, g) := k.foot y.p u v
              if (y.p - x.p).len < known && (k.at_ f g - y.p).len < size * 1e-9 then (y, f, g) else (z, u, v)
            also := also.push (j, x, max 0 (min 1 u), max 0 (min 1 v))
          else if !(hits ++ tips).any fun (i, y, _, _) => i = j && (y.p - x.p).len < blur then
            tips := tips.push (j, x, max 0 (min 1 u), max 0 (min 1 v))
          continue
        if let some (y, u, v) := s.whence k i x u v size then
          if !(hits ++ also).any fun (i, z, _, _) => i = j && (z.p - y.p).len < near then also := also.push (j, y, u, v)
          continue
        hits := hits.push (j, x, max 0 (min 1 u), max 0 (min 1 v))
        seen := seen.push x.p
        more := more.modify i (·.push (along, x))
  let mut knots : Array Knot := #[]
  let mut nodes : Array Nat := #[]
  for i in [0:s.knots.size] do
    for (_, x) in (more[i]!).qsort (fun a b => a.1 < b.1) do
      -- (One at a knot takes its place.)
      if !knots.isEmpty && (knots.back!.p - x.p).len < near && !nodes.contains (knots.size - 1) then knots := knots.pop
      nodes := nodes.push knots.size; knots := knots.push x
    let k := s.knots[i]!
    let isNode := s.nodes.contains i
    if !isNode && !knots.isEmpty && (knots.back!.p - k.p).len < near then continue
    if isNode then nodes := nodes.push knots.size
    knots := knots.push k
  return { s with knots, nodes, hits := s.hits ++ hits, near := s.near ++ also, tips := s.tips ++ tips }

/-- Whether two sheets are on one surface somewhere: at some place of the first on the second, and
all about it (those that only touch, along a line it may be, part again off it). -/
def twins (a b : Skin) (ga gb : Grid) (size : Float) : Bool := Id.run do
  if !meets ga.lo ga.hi gb.lo gb.hi then return false
  let near := size * 1e-7
  let pad : Pt := ⟨near, near, near⟩
  let du := 0.3 / ga.nu.real; let dv := 0.3 / ga.nv.real
  -- (Two flat ones that lean are on no one surface.)
  if let (.plane _ x, .plane _ y) := (a.form, b.form) then
    if (x.unit.cross y.unit).len > 1e-3 then return false
  for i in ga.tree.get.meeting (gb.lo - pad) (gb.hi + pad) do
    let c := ga.cells[i]!
    let mine := ga.square.get[i]!
    let l := ((gb.tree.get.meeting (c.lo - pad) (c.hi + pad)).filter fun (k : Nat) =>
      c.reaches gb.cells[k]! && ((gb.square.get[k]!).cross mine).len < 0.6).map (gb.cells[·]!)
    if l.isEmpty then continue
    for (i, j) in #[(0.0, 0.0), (1, 1), (1, -1), (-1, 1), (-1, -1), (1, 0), (-1, 0), (0, 1), (0, -1)] do
      let u0 := c.u + i * du; let v0 := c.v + j * dv
      let p := a.at_ u0 v0
      if !meets p p (gb.lo - pad) (gb.hi + pad) then continue
      for d in l do
        let h := (p - d.p).dot d.n
        if h < d.low - near || h > d.high + near || !meets p p (d.lo - pad) (d.hi + pad) || !d.holds p then continue
        -- (Held to its borders at the end only: a place past one would else be followed along it.)
        -- (From where it is by the patch's two ways. And only as long as it may be on it.)
        let far := p - d.p
        let ways := d.ways.map fun ((w, _) : Pt × Float) => max (-0.45) (min 0.45 (far.dot w))
        let some (u, v) := b.footNear p (d.u + ways[0]! / gb.nu.real) (d.v + ways[1]! / gb.nv.real) near 0.2 3 | continue
        -- (Where there is nothing past its borders, it is.)
        let (u, v) := if (b.at_ u v - p).len ≥ 0 then (max 0 (min 1 u), max 0 (min 1 v)) else b.foot p d.u d.v
        if (b.at_ u v - p).len < near && ((b.normal u v).unit.cross (a.normal u0 v0).unit).len < 1e-5 then
          -- (Gone from there each way as far as both go: two that touch part by the square of the way, and so are no longer
          -- one soon, but for those too small to tell.)
          let on := fun (x : Float × Float) => Id.run do
            let mut f := u; let mut g := v
            let within := fun (a b : Float) => a ≥ 0 && b ≥ 0 && a ≤ 1 && b ≤ 1
            for i in [1:200] do
              let (s, t) := (u0 + i.real * x.1 * du, v0 + i.real * x.2 * dv)
              if i > 1 && !within s t then return true
              let q := a.at_ s t; let way := (q - p).len
              (f, g) := b.footOut q f g
              if i > 1 && !within f g then return true
              if (b.at_ f g - q).len ≥ min near (max (size * 1e-10) (way * way / size * 0.02)) then return false
              if way > 3e-3 * size then return true
            return true
          if #[(1.0, 0.0), (-1, 0), (0, 1), (0, -1)].all on then return true
          break
  return false

/-- A curve on one of two such sheets, cut where it passes the other's borders. -/
def Strand.cutBy (s : Strand) (k : Skin) (g : Grid) (size : Float) : Strand := Id.run do
  let near := size * 1e-7
  -- (It passes one only in a step that has both its ends on the other's surface, which a plane soon tells, and comes to a
  -- patch by them.)
  let n := s.knots.size
  let on : Array Bool := match k.form with
    | .plane o z => let z := z.unit; s.knots.map fun (x : Knot) => decide (((x.p - o).dot z).abs < 2 * near)
    | _ => s.knots.map fun (_ : Knot) => true
  if !(Array.range (n - 1)).any (fun (i : Nat) => on[i]! && on[i + 1]!) then return s
  -- (What each step lies within, by its knot at the end.)
  let boxes : Array (Pt × Pt) := (Array.range n).map fun (i : Nat) =>
    let a := s.knots[i - 1]!; let b := s.knots[i]!
    let r := (midway a b - (a.p + b.p).smul 0.5).len * 1.5 + near; let pad : Pt := ⟨r, r, r⟩
    (lower a.p b.p - pad, upper a.p b.p + pad)
  let whole : Pt × Pt := boxes.foldl (fun (m b : Pt × Pt) => (lower m.1 b.1, upper m.2 b.2)) boxes[0]!
  let rim := ((g.tree.get.meeting whole.1 whole.2).map (g.cells[·]!)).filter fun (c : Patch) =>
    (min c.u (1 - c.u) * g.nu.real < 1 || min c.v (1 - c.v) * g.nv.real < 1)
  let may : Array Bool := (Array.range (n + 1)).map fun (i : Nat) =>
    decide (0 < i) && decide (i < n) && on[i - 1]! && on[i]! && rim.any fun (c : Patch) => meets c.lo c.hi boxes[i]!.1 boxes[i]!.2
  if !may.any (fun (b : Bool) => b) then return s
  -- The other's numbers along it, none where it is off that surface.
  let foot := fun (p : Pt) => Id.run do
    let mut best := g.cells[0]!; let mut far := 1e300
    for c in g.cells do
      let d := (c.p - p).len
      if d < far then far := d; best := c
    let (u, v) := k.footOut p best.u best.v
    if (k.at_ u v - p).len < near then return some (u, v) else return none
  let l : Array (Option (Float × Float)) := (Array.range n).map fun (i : Nat) => if may[i]! || may[i + 1]! then foot (s.knots[i]!).p else none
  -- The other's four borders, each as how far past it a place is, where along it, and the place so far along.
  let lines : Array ((Float × Float → Float) × (Float × Float → Float) × (Float → Float × Float)) :=
    #[(fun p => p.1, fun p => p.2, fun t => (0, t)), (fun p => p.1 - 1, fun p => p.2, fun t => (1, t)),
      (fun p => p.2, fun p => p.1, fun t => (t, 0)), (fun p => p.2 - 1, fun p => p.1, fun t => (t, 1))]
  -- Whether it passes one at the very knot: on it there, and on its two sides before and after.
  let passes := fun (i : Nat) => Id.run do
    if i = 0 then return false
    let (some (some p), some (some q), some (some r)) := (l[i - 1]?, l[i]?, l[i + 1]?) | return false
    return lines.any fun (f, other, _) => (f q).abs ≤ 1e-8 && (f p).abs > 1e-8 && (f r).abs > 1e-8 && (f p < 0) != (f r < 0) &&
      other q > -1e-8 && other q < 1 + 1e-8
  let mut knots : Array Knot := #[s.knots[0]!]
  let mut nodes : Array Nat := #[0]
  for i in [1:s.knots.size] do
    let mut found : Array (Float × Knot) := #[]
    if let (some p, some q) := (l[i - 1]!, l[i]!) then
      for (f, other, line) in lines do
        if (f p < -1e-8 && f q > 1e-8) || (f p > 1e-8 && f q < -1e-8) then
          let mut a := s.knots[i - 1]!; let mut b := s.knots[i]!
          let mut last := p; let mut x := 0.0; let mut y := 1.0
          for _ in [0:50] do
            let some m := s.on a b 0.5 | break
            let (u, v) := k.footOut m.p last.1 last.2
            last := (u, v)
            if (f last < 0) == (f p < 0) then a := m; x := (x + y) / 2 else b := m; y := (x + y) / 2
          let foot := fun (p : Pt) (u v : Float) => line (nearest (fun t => let (u, v) := line t; k.at_ u v) p (other (u, v)))
          if other last > -1e-8 && other last < 1 + 1e-8 && (s.whence k i b last.1 last.2 size foot).isNone then found := found.push (x, b)
    for (_, x) in found.qsort (fun a b => a.1 < b.1) do
      if (x.p - knots.back!.p).len < near * 10 then
        if !nodes.contains (knots.size - 1) then nodes := nodes.push (knots.size - 1)
      else nodes := nodes.push knots.size; knots := knots.push x
    let x := s.knots[i]!
    let isNode := s.nodes.contains i || passes i
    if !found.isEmpty && (x.p - knots.back!.p).len < near * 10 then
      if isNode then knots := knots.pop.push x
      continue
    if isNode then nodes := nodes.push knots.size
    knots := knots.push x
  return { s with knots, nodes }

/-- How far a place is from a curve, where that is not far, with the place there and the knot after it. -/
def Strand.off (s : Strand) (p : Pt) : Float × Nat × Knot := Id.run do
  let gap := fun (a b : Knot) =>
    let w := b.p - a.p
    let t := max 0 (min 1 ((p - a.p).dot w / (w.dot w + 1e-300)))
    (p - (a.p + w.smul t)).len
  let mut far := 1e300; let mut at_ := 1
  for i in [1:s.knots.size] do
    let d := gap s.knots[i - 1]! s.knots[i]!
    if d < far then far := d; at_ := i
  let some a := s.knots[at_ - 1]? | return (far, at_, default)
  let some b := s.knots[at_]? | return (far, at_, default)
  let mut a := a; let mut b := b
  for _ in [0:40] do
    let l := (b.p - a.p).len
    if far > l || l == 0 then break
    let some m := s.on a b 0.5 | break
    if (p - m.p).dot m.way * ((b.p - a.p).dot m.way) > 0 then a := m else b := m
    far := gap a b
  return (far, at_, a)


/-- Whether two knots as near each other as that are one place of a sheet, that of the one's `m`th, if the other is on it:
between the numbers of both it stays there. One that folds comes by again further on, and has been elsewhere in between. -/
def Knot.stays (k : Knot) (on : Array Nat) (m : Nat) (l : Knot) (on' : Array Nat) (skins : Array Skin) (size : Float) : Bool :=
  (Array.range on'.size).any fun (n : Nat) =>
    on'[n]! = on[m]! && #[0.25, 0.5, 0.75].all fun (t : Float) =>
      let to := fun (c : Nat) => k.par[2 * m + c]! + t * (l.par[2 * n + c]! - k.par[2 * m + c]!)
      ((skins[on[m]!]!).at_ (to 0) (to 1) - k.p).len < size * 1e-5

/-- A corner put on a curve of two sheets, if it is on it and is none yet. (On it on both: with the numbers of another layer
the curve would go there from the one knot and back to the next.) -/
def Strand.mark (s : Strand) (x : Knot) (skins : Array Skin) (size : Float) : Strand := Id.run do
  if s.nodes.any fun i => ((s.knots[i]!).p - x.p).len < size * 1e-5 then return s
  for i in [1:s.knots.size] do
    let a := s.knots[i - 1]!; let b := s.knots[i]!
    if holds #[a, b] x.p (size * 1e-6) && (x.p - a.p).dot (b.p - a.p) ≥ 0 && (x.p - b.p).dot (b.p - a.p) ≤ 0 then
      let (_, _, own) := s.off x.p
      -- (Where its own place there is found.)
      if (own.p - x.p).len < size * 1e-5 &&
        !((Array.range s.owners.size).all fun (m : Nat) => x.stays s.owners m own s.owners skins size) then return s
      let way := if x.way.len == 0 then (b.p - a.p).unit else a.way.mix b.way (min 1 ((x.p - a.p).len / (b.p - a.p).len))
      let x := { x with way := way.unit }
      return { s with
        knots := s.knots.extract 0 i ++ #[x] ++ s.knots.extract i s.knots.size
        nodes := s.nodes.filter (· < i) ++ #[i] ++ (s.nodes.filter (· ≥ i)).map (· + 1) }
  return s

/-- Whether two places have the same numbers, or nearly, on a sheet: that of the one's `m`th, if the other is on it. -/
def Knot.alike (k : Knot) (on : Array Nat) (m : Nat) (l : Knot) (on' : Array Nat) (tol : Float) : Bool :=
  (Array.range on'.size).any fun (n : Nat) =>
    on'[n]! = on[m]! && #[0, 1].all fun (c : Nat) => (k.par[2 * m + c]! - l.par[2 * n + c]!).abs ≤ tol

/-- What a place on two sheets is solved to, for a shape of size one. -/
def solved : Float := 1e-10

/-- How well a place is known where two things cross with such a sine between them: what it is solved to over
that, twice it where they touch, and where they lie along each other the root of it. -/
def knownAt (sine size : Float) : Float :=
  max (size * 1e-6) (min (size * solved.sqrt) (2 * solved * size / (sine.abs + 1e-300)))

/-- Whether two sheets cross in a curve only for how well they are known: it runs beside borders of them, at each place one of
those about it, and from it to that the two are nowhere further apart than that: as far as both together are held. (From it to
that in the numbers of the sheet whose border it is, over what folds between.) -/
def Strand.beside (t : Strand) (about : Pt → Array Strand) (skins : Array Skin) (size : Float) : Bool :=
  -- The borders it is beside at a place, of some: along them, or those by which it may only pass as well.
  let at_ := fun (x : Float) (about : Pt → Array Strand) (passing : Bool) =>
    -- (Between two knots, and at its ends: where one is a true passing of another border, it is the furthest there.)
    let i := (x * (t.knots.size - 1).real).toUInt64.toNat
    let k := if x == 0 || x == 1 then t.knots[i]! else (t.on t.knots[i]! t.knots[i + 1]! 0.5).getD t.knots[i]!
    -- (It goes as it does from knot to knot: where the two touch, what they are square to does not tell which way.)
    let goes := ((t.knots[min (i + 1) (t.knots.size - 1)]!).p - (t.knots[min i (t.knots.size - 2)]!).p).unit
    (about k.p).filter fun (e : Strand) =>
      #[0, 1].any (fun slot => e.owners.contains t.owners[slot]!) &&
      let (far, _, q) := e.off k.p
      far < 1e-3 * size && (passing || (goes.cross q.way).len < 0.1) && #[0, 1].all fun slot =>
        match e.owners.findIdx? (· = t.owners[slot]!) with
        | none => true
        | some m =>
          let (s, o) := (skins[t.owners[slot]!]!, skins[t.owners[1 - slot]!]!)
          let way := #[0.25, 0.5, 0.75, 1].map fun (y : Float) =>
            let to := fun (i : Nat) => k.par[2 * slot + i]! + y * (q.par[2 * m + i]! - k.par[2 * slot + i]!)
            s.at_ (to 0) (to 1)
          -- (Also past the other's border, where the one it runs beside goes on over the next sheet.)
          (o.keeps way k.par[2 * (1 - slot)]! k.par[2 * (1 - slot) + 1]! size o.footOut).isSome
  -- (The one it runs along in the middle, or another it goes over to, that it runs along as well.)
  let first := at_ 0.5 about false
  !first.isEmpty && #[0.0, 1, 0.3, 0.7, 0.1, 0.9].all fun (x : Float) =>
    !(at_ x (fun _ => first) true).isEmpty || !(at_ x about false).isEmpty

/-- How well a place of a curve is known: on a crossing by how flat its two sheets cross. -/
def Strand.known (s : Strand) (skins : Array Skin) (k : Knot) (size : Float) : Float :=
  if s.owners.size != 2 || k.par.size < 4 then size * 1e-6 else
    let way := fun (slot : Nat) => ((skins[s.owners[slot]!]!).normal k.par[2 * slot]! k.par[2 * slot + 1]!).unit
    knownAt ((way 0).cross (way 1)).len size

/-- The same on a border, which is known itself: by how flat it passes the sheets it passes there. -/
def Strand.knownBorder (s : Strand) (skins : Array Skin) (k : Knot) (size : Float) : Float :=
  s.hits.foldl (init := size * 1e-6) fun far (c, x, u, v) =>
    if (x.p - k.p).len > size * solved.sqrt then far else max far (knownAt (x.way.unit.dot ((skins[c]!).normal u v).unit) size)

/-- A curve with a corner where another comes to its inside, that corner known so well. (Were one it has
already looked for any wider, one of two that are not the same would be lost to this curve. One that is off it, if only by so
little, is asked whether it is at that knot of this curve at all.) -/
def Strand.met (s : Strand) (p : Pt) (size known : Float) (is : Knot → Bool := fun _ => true) : Strand :=
  if s.nodes.any fun i => ((s.knots[i]!).p - p).len < known then s else
    let (far, i, x) := s.off p
    if far > size * 1e-6 || (x.p - p).len > size * 1e-6 || (far > size * 1e-8 && !is x) then s else
    if (x.p - (s.knots[i - 1]!).p).len < size * 1e-9 then { s with nodes := (s.nodes.push (i - 1)).qsort (· < ·) } else
    { s with
      knots := s.knots.extract 0 i ++ #[x] ++ s.knots.extract i s.knots.size
      nodes := s.nodes.filter (· < i) ++ #[i] ++ (s.nodes.filter (· ≥ i)).map (· + 1) }

/-- The least of what is in one group with each, of so many joined by pairs. -/
def groups (n : Nat) (pairs : Array (Nat × Nat)) : Array Nat := Id.run do
  let mut up := Array.range n
  let root := fun (up : Array Nat) (i : Nat) => Id.run do
    let mut i := i
    for _ in [0:n] do if up[i]! = i then break else i := up[i]!
    return i
  for (a, b) in pairs do
    let x := root up a; let y := root up b
    -- (The two asked for straight to it as well, so that no way there is gone twice.)
    for i in #[x, y, a, b] do up := up.set! i (min x y)
  -- (What each goes to is before it, and told already.)
  return (Array.range n).foldl (init := up) fun up i => up.set! i up[up[i]!]!

/-- For each sheet all that are on one surface with it, from those before each that are. -/
def palsOf (same : Array (Array Nat)) : Array (Array Nat) :=
  (Array.range same.size).foldl (init := same) fun l j => same[j]!.foldl (init := l) fun l i => l.modify i (·.push j)

/-- How far off a sheet, at the most, its sides are looked at, for a shape of size one. -/
def lookedAt : Float := 5e-9

/-- A part of a curve between two corners. -/
structure Piece where
  owners : Array Nat
  knots : Array Knot
  first : Nat
  last : Nat
  on : Knot → Knot → Float → Option Knot := fun _ _ _ => none
instance : Inhabited Piece := ⟨{ owners := #[], knots := #[], first := 0, last := 0 }⟩

def Piece.length (p : Piece) : Float := (Array.range (p.knots.size - 1)).foldl (init := 0) fun d i => d + ((p.knots[i + 1]!).p - (p.knots[i]!).p).len

/-- How far a place is from a curve's that should be there, across the curve: along it is no matter. -/
def Knot.across (k : Knot) (p : Pt) : Float := let d := p - k.p; (d - k.way.smul (d.dot k.way)).len

/-- Its knots made as many as keep the cubics between them on the curve. -/
def Strand.fine (s : Strand) (l : Array Knot) (tol : Float) : Array Knot := Id.run do
  let mut l := l
  for round in [0:9] do
    let mut out := #[l[0]!]
    let mut more := false
    for i in [1:l.size] do
      let a := l[i - 1]!; let b := l[i]!
      match s.on a b 0.5 with
      | some m =>
        if l.size < 5 || m.across (midway a b) > tol then out := out.push m; more := more || round < 8
      | none => pure ()
      out := out.push b
    l := out
    if !more then break
  return l

/-! ### Faces -/

/-- A sheet's part of an edge: whether the face looks along its normal, and whether the edge runs
with the face on its left as seen from outside. -/
structure Use where
  piece : Nat
  skin : Nat
  slot : Nat
  out : Bool
  fwd : Bool
deriving Inhabited

/-- Whether a face is on a sheet about a place, and which way it looks. -/
def lookAt (s : Skin) (side : Pt → Float) (u v h : Float) : Option Bool :=
  if u < 0 || v < 0 || u > 1 || v > 1 then none else
    let p := s.at_ u v
    let n := (s.normal u v).unit.smul h
    let a := side (p + n) < 0; let b := side (p - n) < 0
    if a == b then none else some b

/-- A sheet's side test that leaves what lies on one of the sheets before it to that one. -/
def leaves (skins : Array Skin) (same : Array Nat) (grids : Nat → Grid) (p : Pt) (size : Float) : Bool :=
  same.any fun i => Id.run do
    let s := skins[i]!
    let near := size * 1e-7
    let g := grids i
    for k in g.tree.get.about p near do
      let c := g.cells[k]!
      if c.holds p then
        for (f, h) in g.starts c p do
          let (u, v) := s.foot p f h
          if (s.at_ u v - p).len < near && u > 0 && v > 0 && u < 1 && v < 1 then return true
    return false

/-- Which of some numbers is nearest to one, not at either end; the first of two. -/
def placeOf (so : Array Float) (x : Float) : Nat := if so.size < 3 then 0 else
  (Array.range (so.size - 1)).foldl (init := 1) fun (m i : Nat) => if i > 0 && (so[i]! - x).abs < (so[m]! - x).abs then i else m

/-- How far a place is from a piece, with the knot after the nearest there and how far on it is from the one before. -/
def Piece.foot (q : Piece) (p : Pt) (size : Float) : Float × Nat × Float := Id.run do
  let mut d := 1e300; let mut best := 1; let mut along := 0.0
  for i in [1:q.knots.size] do
    let a := (q.knots[i - 1]!).p; let w := (q.knots[i]!).p - a
    let t := max 0 (min 1 ((p - a).dot w / (w.dot w + 1e-300)))
    let e := (p - (a + w.smul t)).len
    if e < d then d := e; best := i; along := t
  -- (Near by, from the cubic, whose chord may be as far from it as two curves are.)
  if d < size * 1e-3 && best < q.knots.size then
    let a := q.knots[best - 1]!; let b := q.knots[best]!
    let mut t := along
    for _ in [0:6] do
      let h := 1e-4
      let x := cubic a b (max 0 (t - h)); let y := cubic a b (min 1 (t + h))
      let w := y - x
      t := max 0 (min 1 (t + (p - cubic a b t).dot w / (w.dot w + 1e-300) * (min 1 (t + h) - max 0 (t - h))))
    d := (p - cubic a b t).len; along := t
  return (d, best, along)
def Piece.off (q : Piece) (p : Pt) (size : Float) : Float := (q.foot p size).1

/-- Whether a knot of one piece lies on another, as far off as `tol`: there, and where sheets that both are on have it. (By
a place where a sheet goes on through itself two curves of it are as one, and are not by its numbers.) -/
def Piece.has (q p : Piece) (k : Knot) (tol size : Float) : Bool :=
  let (d, i, t) := q.foot k.p size
  let a := (q.knots[i - 1]!).par; let b := (q.knots[i]!).par
  d < tol && p.owners.zipIdx.all fun ((j, m) : Nat × Nat) => !q.owners.contains j || q.owners.zipIdx.any fun ((l, n) : Nat × Nat) =>
    l = j && #[0, 1].all fun (c : Nat) => let way := b[2 * n + c]! - a[2 * n + c]!
      (k.par[2 * m + c]! - (a[2 * n + c]! + t * way)).abs ≤ max 1e-3 (0.2 * way.abs)

/-- How near a place on one piece the others that leave its corners come, those that run along it not counted, nor one that
is further from it than `reach` in the numbers of each sheet they share: on another layer of those. -/
def Piece.clear (p : Piece) (beside : Array Piece) (at_ : Knot) (reach size : Float) : Float := Id.run do
  let mut far := 1e300
  for q in beside do
    if !q.owners.any p.owners.contains then continue
    let (d, i, _) := q.foot at_.p size
    if d > size * 5e-8 && d < far then
      let (a, b) := (q.knots[i - 1]!, q.knots[i]!)
      let wide := (Array.range a.par.size).foldl (init := reach) fun (m : Float) (c : Nat) => max m (b.par[c]! - a.par[c]!).abs
      if (Array.range p.owners.size).any fun (m : Nat) => at_.alike p.owners m a q.owners (reach + wide) then far := d
  return far

/-- The pieces at each piece's corners, and those on a sheet of its that pass near it, but itself. -/
def besides (pieces : Array Piece) (corners : Nat) (size : Float) : Array (Array Piece) := Id.run do
  let mut l : Array (Array Nat) := Array.replicate corners #[]
  for i in [0:pieces.size] do
    let p := pieces[i]!
    l := l.modify p.first (·.push i)
    if p.last != p.first then l := l.modify p.last (·.push i)
  let at_ := l
  -- (As far as a look to the side of a piece goes, and what it keeps clear by.)
  let g : Pt := let r := 1e-3 * size; ⟨r, r, r⟩
  let boxes := pieces.map fun p => let (a, b) := boxOf p.knots; (a - g, b + g)
  let all := Boxes.of boxes
  return (pieces.mapIdx fun i p => Task.spawn fun _ => Id.run do
    let mut out := (at_[p.first]! ++ at_[p.last]!).filter (· != i)
    let near := all.meeting boxes[i]!.1 boxes[i]!.2
    for j in p.owners do
      for k in near do
        if k != i && pieces[k]!.owners.contains j && !out.contains k then out := out.push k
    return out.map fun k => pieces[k]!).map Task.get

/-- With a knot near each of some places along it, told as parts of its length: where its own lie close together at a corner that
the sheets touch at, none of them may be where it is meant to be looked at. -/
def Piece.knotted (p : Piece) (places : Array Float) : Piece := Id.run do
  let so := p.knots.foldl (init := (#[] : Array Float)) fun (l : Array Float) (k : Knot) =>
    l.push (if l.isEmpty then 0 else l.back! + (k.p - (p.knots[l.size - 1]!).p).len)
  let len := so.back!
  let mut l := #[p.knots[0]!]
  for i in [1:so.size] do
    let a := p.knots[i - 1]!; let b := p.knots[i]!
    for x in places do
      let t := (x * len - so[i - 1]!) / (so[i]! - so[i - 1]!)
      if t > 0 && t < 1 && min t (1 - t) * (so[i]! - so[i - 1]!) > 0.1 * len then
        if let some m := p.on a b t then
          if m.par.size = a.par.size then l := l.push m
    l := l.push b
  return { p with knots := l }

/-- What is beside a piece: for each sheet it is on (`slot`) that goes on to its left, and to its right, whether what is over it there and
what is under it is within, if that is the same all along it; and the same looked at by itself, at each of three places. -/
structure Looks where
  first : Array (Nat × Bool × Option (Bool × Bool))
  see : Nat → Bool → Nat → Bool × Bool
deriving Inhabited
def looksOf (skins : Array Skin) (side : Pt → Float) (p : Piece) (size : Float) (same : Array (Array Nat))
    (beside : Array Piece) (grids : Nat → Grid := fun i => skins[i]!.grid 1e300) : Looks :=
  let p := p.knotted #[0.36, 0.5, 0.66]
  let so := (Array.range (p.knots.size - 1)).foldl (init := #[(0 : Float)]) fun l k => l.push (l.back! + ((p.knots[k + 1]!).p - (p.knots[k]!).p).len)
  let len := so.back!
  let eps : Float := min (5e-4 * size) (0.02 * len)
  -- (Two that touch along the edge part by the square of the way off it: less than that.)
  let rise := max (2e-11 * size) (eps * eps / size * 0.02)
  let places := #[placeOf so (0.5 * len), placeOf so (0.36 * len), placeOf so (0.66 * len)]
  -- (Between two edges that close on each other there is but so much room.)
  let room := places.map fun k => Thunk.mk fun _ => 0.3 * p.clear beside p.knots[k]! 0.01 size
  -- How far beside the piece it is looked at there, in the sheet's numbers, and how far off the sheet.
  let beside : Nat → Nat → Float × Float × Float × Float × Float := fun slot i =>
      let j := p.owners[slot]!
      let s := skins[j]!
      let at_ := places[i]!; let room : Float := room[i]!.get
      let k := p.knots[at_]!
      let u := k.par[2 * slot]!; let v := k.par[2 * slot + 1]!
      -- (To the left in the sheet's numbers is to the left on it, by a fold too, where its two ways are one: then
      -- square to the edge.)
      -- (That way from the knots on both its sides, each by how near it is: by a tip the two ways nearly cancel along the
      -- edge, and what is left of them has the wrong sign if it is only as good as from the one knot to the other.)
      let (x, y) := (p.knots[at_ - 1]!, p.knots[at_ + 1]!)
      let more : Float := max 0.015625 (min 64 (((k.p - x.p).len + 1e-300) / ((y.p - k.p).len + 1e-300)))
      let goes := fun (i : Nat) => (y.par[i]! - k.par[i]!) * more + (k.par[i]! - x.par[i]!) / more
      let wu : Float := goes (2 * slot); let wv : Float := goes (2 * slot + 1)
      let (au, av) := s.rates u v; let along := au.smul wu + av.smul wv
      let stretch := (av.len + 1e-12 * size) / (au.len + 1e-12 * size)
      let (a, b) := (-wv * stretch, wu / stretch)
      let back := (au.smul a + av.smul b).dot along / along.dot along
      let (a, b) := (a - back * wu, b - back * wv)
      let much := 1 / ((au.smul a + av.smul b).len + 1e-300)
      let (a, b) := (a * much, b * much)
      -- (By a fold of the sheet little of space is much of its numbers: no more than a part of those.)
      let eps := min (min eps room) (0.01 / (max a.abs b.abs))
      let rise := max (2e-11 * size) (min rise (eps * eps / size * 0.02))
      (u, v, eps * a, eps * b, rise)
  let within := fun (u v : Float) => u ≥ 0 && v ≥ 0 && u ≤ 1 && v ≤ 1
  let on := (Array.range p.owners.size).flatMap fun slot => let (u, v, a, b, _) := beside slot 0
    (#[(true, 1), (false, -1)] : Array (Bool × Float)).filterMap fun (left, way) => if within (u + way * a) (v + way * b) then some (slot, left) else none
  let see := fun (slot : Nat) (left : Bool) (i : Nat) =>
    let (u, v, a, b, rise) := beside slot i; let way := if left then 1 else -1
    let (u, v) := (u + way * a, v + way * b); let j := p.owners[slot]!; let s := skins[j]!; let k := p.knots[places[i]!]!
    if !within u v || (!same[j]!.isEmpty && leaves skins same[j]! grids (s.at_ u v) size) then (false, false) else
      -- (Off it by more than a sheet is known to, if the others of the edge are further yet.)
      let q := s.at_ u v
      let apart := (Array.range p.owners.size).foldl (init := 1e300) fun d i =>
        if i = slot || d < 2e-11 * size then d else
          let o := skins[p.owners[i]!]!
          let (f, g) := o.foot q k.par[2 * i]! k.par[2 * i + 1]!
          min d (o.at_ f g - q).len
      let w := (s.normal u v).unit.smul (if p.owners.size < 2 then rise else max rise (min (lookedAt * size) (0.1 * apart)))
      (decide (side (q + w) < 0), decide (side (q - w) < 0))
  -- (Two that end there, and no more, have the same on either side of them both; two that cross well part what is about the edge in
  -- four, and both sides of the one tell of all four.)
  let two := p.owners.size = 2 && p.owners.all fun (j : Nat) => same[j]!.isEmpty
  let square := fun (m : Nat) => let k := p.knots[places[0]!]!; ((skins[p.owners[m]!]!).normal k.par[2 * m]! k.par[2 * m + 1]!).unit
  let way := ((p.knots[places[0]! + 1]!).p - (p.knots[places[0]! - 1]!).p).unit
  let first := if two && on.size = 2 && on[0]!.1 != on[1]!.1 then
      let (l, m) := (on[0]!.2, on[1]!.2); let (x, y) := see 0 l 0
      #[(0, l, some (x, y)), (1, m, some (if l == m then (y, x) else (x, y)))]
    else if two && on.size = 4 && (way.dot ((square 0).cross (square 1))).abs > 0.2 then
      let l := see 0 true 0; let r := see 0 false 0
      -- (Its left half is over the other or under it, and what is over that half to the left of the other or to the right.)
      let left : Bool := (square 1).dot ((square 0).cross way) > 0; let over : Bool := ((square 1).cross way).dot (square 0) > 0
      let there := fun (left over : Bool) => let x := if left then l else r; if over then x.1 else x.2
      #[(0, true, some l), (0, false, some r), (1, true, some (there left over, there (!left) over)), (1, false, some (there left (!over), there (!left) (!over)))]
    else on.map fun (slot, left) => let x := see slot left 0; (slot, left, if see slot left 1 == x then some x else none)
  { first, see }

def Use.from_ (pieces : Array Piece) (e : Use) : Nat := let p := pieces[e.piece]!; if e.fwd then p.first else p.last
def Use.to (pieces : Array Piece) (e : Use) : Nat := let p := pieces[e.piece]!; if e.fwd then p.last else p.first

/-- Whether looking beside an edge tells nothing: by one of its sheets another is as near there, all along, as that is
looked at from. -/
def blind (skins : Array Skin) (p : Piece) (others : Array Nat) (size : Float) (grids : Nat → Grid) : Bool :=
  let n := p.knots.size; let eps := min (5e-4 * size) (0.02 * p.length)
  (Array.range p.owners.size).any fun slot => let s := skins[p.owners[slot]!]!
  #[n / 2, n / 3, 2 * n / 3].all fun i =>
    let k := p.knots[i]!; let u := k.par[2 * slot]!; let v := k.par[2 * slot + 1]!
    let (a, b) := s.step u v ((s.normal u v).unit.cross k.way)
    let eps := min eps (0.01 / (worst #[a, b] + 1e-300))
    #[eps, -eps].any fun e =>
      let (u, v) := (u + e * a, v + e * b)
      u ≥ 0 && v ≥ 0 && u ≤ 1 && v ≤ 1 && others.any fun o => o != p.owners[slot]! &&
        let q := s.at_ u v; let t := skins[o]!
        let c := (grids o).cells.foldl (init := (1e300, 0.0, 0.0)) fun m c => let d := (c.p - q).len; if d < m.1 then (d, c.u, c.v) else m
        let (f, g) := t.foot q c.2.1 c.2.2
        -- (Of two that touch, a quarter as far half way.)
        (t.at_ f g - q).len < 4 * lookedAt * size

/-- What looking does not tell is told by what the faces need: at each corner as many of a sheet's edges come as go. Where
they do not, the shortest way on over edges that looking tells nothing of is gone as well (or not gone, if it was the
other way). Each such edge has then to have one face on either side: one that has not is gone by a sheet round over others
of them and back, if there is a way. -/
def settled (skins : Array Skin) (pieces : Array Piece) (corners : Nat) (size : Float) (uses : Array Use)
    (open_ : Array (Array Nat)) (grids : Nat → Grid := fun i => skins[i]!.grid 1e300) : Except String (Array Use) := do
  let mut meet : Array (Array Nat) := Array.replicate corners #[]
  for i in [0:pieces.size] do
    let p := pieces[i]!
    meet := meet.modify p.first (·.push i)
    if p.last != p.first then meet := meet.modify p.last (·.push i)
  let at_ := meet
  -- Those of each edge, and how many more faces go along it than against it.
  let each := fun (uses : Array Use) =>
    uses.foldl (init := (Array.replicate pieces.size #[] : Array (Array Use))) fun l e => l.modify e.piece (·.push e)
  let sided := fun (l : Array Use) => l.foldl (init := (0 : Int)) fun n e => if e.fwd then n + 1 else n - 1
  -- (Told once it is asked for, and once.)
  let untold : Array (Thunk Bool) := (Array.range pieces.size).map fun k => Thunk.mk fun _ =>
    let p := pieces[k]!; let near := #[p.first, p.last].flatMap fun c => at_[c]!.flatMap fun i => pieces[i]!.owners
    !open_[k]!.isEmpty || blind skins p (near.foldl (fun l j => if l.contains j then l else l.push j) #[]) size grids
  -- The shortest way for a sheet from a corner to one that is sought, over edges it may go as well.
  let way := fun (uses : Array (Array Use)) (j : Nat) (out : Bool) (start : Nat) (sought : Nat → Bool) => Id.run do
    -- Each corner come to: how far, whether gone on from, and by which edge from which of them.
    let mut found : Array (Nat × Float × Bool × Use × Nat) := #[(start, 0, false, default, 0)]
    for _ in [0:corners] do
      let mut next : Option Nat := none
      for i in [0:found.size] do
        if !found[i]!.2.2.1 && found[i]!.2.1 < (next.map fun k => found[k]!.2.1).getD 1e300 then next := some i
      let some i := next | return none
      let (c, far, _) := found[i]!
      if sought c then
        let mut l : Array Use := #[]; let mut i := i
        for _ in [0:found.size] do
          if i = 0 then break
          let (_, _, _, e, from_) := found[i]!
          l := l.push e; i := from_
        return some (c, l)
      found := found.modify i fun (c, far, _, x) => (c, far, true, x)
      for k in at_[c]! do
        let p := pieces[k]!; let one := sided uses[k]!
        for slot in [0:p.owners.size] do
          if p.owners[slot]! != j then continue
          for fwd in [true, false] do
            let e : Use := ⟨k, j, slot, out, fwd⟩
            if e.from_ pieces != c || uses[k]!.any (fun f => f.slot = slot && f.out == out && f.fwd == fwd) then continue
            -- (Sooner over one that has then a face on either side than over one that has not.)
            let far := far + p.length + if (one + if fwd then 1 else -1).natAbs < one.natAbs then 0 else size
            let to := e.to pieces
            let was := found.findIdx? (·.1 = to)
            if (was.map fun i => found[i]!.2.1).getD 1e300 ≤ far || !untold[k]!.get then continue
            match was with
            | some w => found := found.set! w (to, far, false, e, i)
            | none => found := found.push (to, far, false, e, i)
    return none
  let gone := fun (uses : Array Use) (e : Use) =>
    let back := fun (f : Use) => f.piece = e.piece && f.slot = e.slot && f.out == e.out && f.fwd != e.fwd
    if uses.any back then uses.filter (!back ·) else uses.push e
  let mut uses := uses; let mut turned : Array Nat := #[]
  let own := uses.groupByKey fun e => (e.skin, e.out)
  for j in [0:skins.size] do
    for out in [true, false] do
      -- How many more of its edges come to each corner than go.
      let mut over : Std.HashMap Nat Int := {}
      for e in own.getD (j, out) #[] do
        over := over.alter (e.to pieces) fun n => some (n.getD 0 + 1)
        over := over.alter (e.from_ pieces) fun n => some (n.getD 0 - 1)
      let starts := (over.toArray.filterMap fun (c, n) => if n > 0 then some c else none).qsort (· < ·)
      for start in starts do
        for _ in [0:(over.getD start 0).toNat] do
          let some (c, l) := way (each uses) j out start (fun c => over.getD c 0 < 0) | break
          over := over.alter start fun n => some (n.getD 0 - 1)
          over := over.alter c fun n => some (n.getD 0 + 1)
          uses := l.foldl gone uses; turned := turned ++ l.map (·.piece)
  let odd := fun (uses : Array (Array Use)) => (Array.range pieces.size).filter fun k => sided uses[k]! != 0
  for _ in [0:pieces.size] do
    let own := each uses; let l := odd own
    let better := l.findSome? fun k => Id.run do
      let p := pieces[k]!; let fwd : Bool := sided own[k]! < 0
      for slot in [0:p.owners.size] do
        for out in [true, false] do
          let e : Use := ⟨k, p.owners[slot]!, slot, out, fwd⟩
          if own[k]!.any (fun f => f.slot = slot && f.out == out && f.fwd == fwd) || !untold[k]!.get then continue
          let now := gone uses e
          let some (_, l') := way (each now) e.skin out (e.to pieces) (· = e.from_ pieces) | continue
          -- (A face by itself is on the left of what goes round it.)
          let round := l'.push e
          let left := round.foldl (init := (0 : Float)) fun m e => Id.run do
            let l := pieces[e.piece]!.knots.map fun k => (k.par[2 * e.slot]!, k.par[2 * e.slot + 1]!)
            let mut m := m
            for i in [1:l.size] do
              let (a, b) := l[i - 1]!; let (c, d) := l[i]!
              m := m + (if e.fwd == out then 1 else -1) * (a * d - b * c)
            return m
          let alone := round.all fun e => !own[e.piece]!.any fun f => f.slot = e.slot && f.out == out
          if alone && left ≤ 0 then continue
          let now := l'.foldl gone now
          if (odd (each now)).size < l.size then return some (now, #[k] ++ l'.map (·.piece))
      return none
    let some (now, l) := better | break
    uses := now; turned := turned ++ l
  let last := each uses
  for k in turned do
    if sided last[k]! != 0 then
      throw s!"a side that is not told, about {repr (pieces[k]!.knots[pieces[k]!.knots.size / 2]!).p}"
  return uses

structure Face where
  skin : Nat
  out : Bool
  loops : Array (Array Use)
deriving Inhabited

structure Net where
  skins : Array Skin
  pieces : Array Piece
  corners : Array Pt
  faces : Array Face
  size : Float

def trail (pieces : Array Piece) (l : Array Use) : Array (Float × Float) := Id.run do
  let mut out := #[]
  for e in l do
    let k := (pieces[e.piece]!).knots
    let k := if e.fwd then k else k.reverse
    for x in k.pop do out := out.push (x.par[2 * e.slot]!, x.par[2 * e.slot + 1]!)
    -- (The end too: at a tip the next begins elsewhere.)
    if let some x := k.back? then out := out.push (x.par[2 * e.slot]!, x.par[2 * e.slot + 1]!)
  return out

/-- From where to where a loop goes in its sheet's numbers. Between two knots it may turn back past both: as a parabola
does, by less than its middle is off theirs. -/
def reachIn (pieces : Array Piece) (s : Skin) (l : Array Use) : (Float × Float) × (Float × Float) :=
  l.foldl (init := ((1, 0), (1, 0))) fun (all : (Float × Float) × (Float × Float)) (e : Use) =>
    let p := pieces[e.piece]!; let i := 2 * e.slot
    (Array.range (p.knots.size - 1)).foldl (init := all) fun ((u, v) : (Float × Float) × (Float × Float)) (k : Nat) =>
      let a := p.knots[k]!; let b := p.knots[k + 1]!
      let (x, y) := ((a.par[i]! + b.par[i]!) / 2, (a.par[i + 1]! + b.par[i + 1]!) / 2)
      -- (Found between its knots it may have its place alone.)
      let (x, y) : Float × Float := match p.on a b 0.5 with
        | some m => if m.par.size > i + 1 then (m.par[i]!, m.par[i + 1]!) else s.foot m.p x y
        | none => (x, y)
      let wider := fun ((lo, hi) : Float × Float) (a m b : Float) =>
        let bow := (a + b - 2 * m).abs; let past := if 2 * bow > (b - a).abs then bow else 0
        ((min lo (min a b - past), max hi (max a b + past)) : Float × Float)
      (wider u a.par[i]! x b.par[i]!, wider v a.par[i + 1]! y b.par[i + 1]!)

def area (l : Array (Float × Float)) : Float := Id.run do
  let mut s := 0.0
  for i in [0:l.size] do
    let a := l[i]!; let b := l[(i + 1) % l.size]!
    s := s + (a.1 * b.2 - a.2 * b.1)
  return s / 2

def within (l : Array (Float × Float)) (p : Float × Float) : Bool := Id.run do
  let mut odd := false
  for i in [0:l.size] do
    let a := l[i]!; let b := l[(i + 1) % l.size]!
    if (a.2 > p.2) != (b.2 > p.2) then
      if p.1 < a.1 + (p.2 - a.2) / (b.2 - a.2) * (b.1 - a.1) then odd := !odd
  return odd

/-- The loops of one sheet's edges, each face's on its left, and the faces they bound. -/
def facesOf (skins : Array Skin) (pieces : Array Piece) (j : Nat) (out : Bool) (uses : Array Use) : Except String (Array Face) := do
  let s := skins[j]!
  let from_ := fun (e : Use) => let p := pieces[e.piece]!; if e.fwd then p.first else p.last
  let to := fun (e : Use) => let p := pieces[e.piece]!; if e.fwd then p.last else p.first
  -- Those that go on from each corner, and which are left.
  let starts := (Array.range uses.size).groupByKey fun i => from_ uses[i]!
  let mut left := Array.replicate uses.size true
  let mut loops : Array (Array Use) := #[]
  for n in [0:uses.size] do
    let i := uses.size - 1 - n
    if !left[i]! then continue
    let e0 := uses[i]!
    left := left.set! i false
    let mut l := #[e0]
    for _ in [0:uses.size + 1] do
      let e := l.back!
      let here := (starts.getD (to e) #[]).filter (left[·]!)
      if to e = from_ e0 && here.isEmpty then break
      -- Of those that go on from here, the first round from the way back.
      let k := let p := pieces[e.piece]!; if e.fwd then p.knots.back! else p.knots[0]!
      let n := (s.normal k.par[2 * e.slot]! k.par[2 * e.slot + 1]!).unit
      let n := if out then n else -n
      let back := if e.fwd then -k.way else k.way
      let turn := fun (f : Use) =>
        let p := pieces[f.piece]!
        let d := if f.fwd then (p.knots[0]!).way else -(p.knots.back!).way
        let t := Float.atan2 (-((back.cross d).dot n)) (back.dot d)
        if t < 1e-9 then t + 2 * pi else t
      let mut best : Option (Use × Float) := if to e = from_ e0 then some (e0, turn e0) else none
      for i in here do
        let t := turn uses[i]!
        if t < (best.map (·.2)).getD 1e300 then best := some (uses[i]!, t)
      match best with
      | none => throw s!"a loop is open at {repr k.p} on sheet {j}"
      | some (f, _) =>
        if f.piece = e0.piece && f.fwd = e0.fwd then break
        l := l.push f
        for i in here do
          let g := uses[i]!
          if g.piece = f.piece && g.fwd = f.fwd && g.slot = f.slot then left := left.set! i false
    loops := loops.push l
  let polys := loops.map fun l => let t := trail pieces l; (l, t, (if out then 1 else -1) * area t)
  let outer := polys.filter (·.2.2 > 0)
  let mut faces := outer.map fun (l, t, a) => ((⟨j, out, #[l]⟩ : Face), t, a)
  for (l, t, a) in polys do
    if a > 0 then continue
    let mut best : Option Nat := none
    for i in [0:faces.size] do
      let (_, t', a') := faces[i]!
      if a' > -a && within t' t[t.size / 3]! then
        let least := match best with | some b => (faces[b]!).2.2 | none => 1e300
        if a' < least then best := some i
    match best with
    | some b => faces := faces.modify b fun (f, t, a) => ({ f with loops := f.loops.push l }, t, a)
    | none =>
      let p := pieces[l[0]!.piece]!
      throw s!"a hole in no face of sheet {j}, by {repr p.knots[p.knots.size / 2]!.p}"
  return faces.map (·.1)

/-- What of each piece is a face's, as all its sheets are looked at from beside it; and of each piece on which of its sheets that is not
told. What is over a sheet and under it is the same all over a part of it between the pieces on it: so one look beside each tells, if
those of all about a part agree. (A curve that bounds nothing may not have been found, and some that touch there are not to be told
apart.) Else each is told by most of three places. -/
def usesOf (skins : Array Skin) (side : Pt → Float) (pieces : Array Piece) (corners : Nat) (size : Float) (same : Array (Array Nat))
    (grids : Nat → Grid := fun i => skins[i]!.grid 1e300) : Array Use × Array (Array Nat) := Id.run do
  let near := besides pieces corners size
  let looks := (pieces.mapIdx fun i p => Task.spawn fun _ => looksOf skins side p size same near[i]! grids).map Task.get
  let halves := (looks.mapIdx fun i l => l.first.map fun (slot, left, x) =>
    ((⟨i, (pieces[i]!).owners[slot]!, slot, true, left⟩ : Use), x)).flatten
  let own := halves.groupByKey (·.1.skin)
  let told := ((Array.range skins.size).map fun j => Task.spawn fun _ =>
    let l := own.getD j #[]
    let seen : Std.HashMap (Nat × Nat × Bool) (Option (Bool × Bool)) := .ofList (l.map fun (e, x) => ((e.piece, e.slot, e.fwd), x)).toList
    let parts := match facesOf skins pieces j true (l.map (·.1)) with
      | .ok faces => faces.map fun f => f.loops.flatten
      | .error _ => #[]
    let parts := if parts.foldl (fun n p => n + p.size) 0 = l.size then parts else l.map (#[·.1])
    parts.flatMap fun part =>
      let first := fun (e : Use) => seen.getD (e.piece, e.slot, e.fwd) default
      if (first part[0]!).isSome && part.all fun e => first e == first part[0]! then part.map fun e => (e, first e) else
        part.map fun e =>
          let see := (looks[e.piece]!).see e.slot e.fwd
          let x := see 0; let y := see 1
          (e, if x == y then some x else let z := see 2; if z == x then some x else if z == y then some y else none)).flatMap Task.get
  let sides := told.groupByKey fun (e, _) => (e.piece, e.slot)
  let mut uses := #[]; let mut open_ : Array (Array Nat) := Array.replicate pieces.size #[]
  for i in [0:pieces.size] do
    for slot in [0:pieces[i]!.owners.size] do
      let l := sides.getD (i, slot) #[]
      if l.any (·.2.isNone) then open_ := open_.modify i (·.push slot) else
        let faces := (l.qsort fun a b => a.1.fwd && !b.1.fwd).filterMap fun (e, x) =>
          x.bind fun (over, under) => if over == under then none else some { e with out := under, fwd := e.fwd == under }
        -- (Where a face goes on over it, it is no edge of that.)
        if faces.size < 2 || faces[0]!.out != faces[1]!.out then uses := uses ++ faces
  return (uses, open_)

/-- Near enough to tell its sign: a third of the integral of `(x - c) · n` over a face. -/
def Net.third (n : Net) (f : Face) (c : Pt) : Float := Id.run do
  let s := n.skins[f.skin]!
  -- (Of long rows of points, some.)
  let polys := f.loops.map fun l => let t := trail n.pieces l; let k := t.size / 300 + 1; (Array.range ((t.size + k - 1) / k)).map fun i => t[i * k]!
  let k := 48
  let mut sum := 0.0
  for i in [0:k] do
    for j in [0:k] do
      let u := (i.real + 0.5) / k.real; let v := (j.real + 0.5) / k.real
      if (polys.foldl (fun b p => b != within p (u, v)) false) then
        sum := sum + (s.at_ u v - c).dot (s.normal u v)
  return (if f.out then 1 else -1) * sum / (3 * (k * k).real)

/-- The sheets as they are, each a face: turned to agree with one another along their edges. -/
def wholes (skins : Array Skin) (pieces : Array Piece) : Except String (Array Face) := do
  let mut uses : Array Use := #[]
  for h : i in [0:pieces.size] do
    let p := pieces[i]
    if p.owners.size != 2 then throw s!"a border with {p.owners.size} sheets at it, about {repr (p.knots[p.knots.size / 2]!).p}, of sheet {p.owners[0]!}"
    for slot in [0:p.owners.size] do
      let j := p.owners[slot]!
      let s := skins[j]!
      let k := p.knots[p.knots.size / 2]!
      let u := k.par[2 * slot]!; let v := k.par[2 * slot + 1]!
      let (a, b) := s.step u v ((s.normal u v).unit.cross k.way)
      let e := 1e-6 / (a.abs + b.abs)
      let in_ := fun (x : Float) => x ≥ 0 && x ≤ 1
      uses := uses.push ⟨i, j, slot, true, in_ (u + e * a) && in_ (v + e * b)⟩
  -- Over each edge the two go opposite ways, or one is turned over.
  let mut on : Array (Array Nat) := Array.replicate skins.size #[]
  for i in [0:uses.size] do on := on.modify uses[i]!.skin (·.push i)
  let mut turned : Array (Option Bool) := Array.replicate skins.size none
  for first in [0:skins.size] do
    if turned[first]!.isSome then continue
    turned := turned.set! first (some true)
    let mut todo := #[first]
    for _ in [0:skins.size] do
      let some j := todo.back? | break
      todo := todo.pop
      let x := turned[j]!.getD true
      for i in on[j]! do
        let a := uses[i]!; let b := uses[i ^^^ 1]!
        if turned[b.skin]!.isNone then
          turned := turned.set! b.skin (some (if a.fwd == b.fwd then !x else x)); todo := todo.push b.skin
  for i in [0:pieces.size] do
    let a := uses[2 * i]!; let b := uses[2 * i + 1]!
    if (a.fwd == b.fwd) == (turned[a.skin]! == turned[b.skin]!) then throw "sheets that have no one side out"
  let faces ← ((Array.range skins.size).map fun j => Task.spawn fun _ =>
    let out := turned[j]!.getD true
    facesOf skins pieces j out (on[j]!.map fun i => let e := uses[i]!; { e with out, fwd := e.fwd == out })).mapM fun t => t.get
  return faces.flatten

/-- For each sheet where the curves two sheets after it share with it begin: at what passes a border. -/
def startsOf (edges : Array Strand) (n : Nat) (of_ : Strand → Array (Nat × Knot × Float × Float) := fun t => t.hits ++ t.near) :
    Array (List (Nat × Array Float)) := Id.run do
  let mut starts : Array (List (Nat × Array Float)) := Array.replicate n []
  for t in edges do
    for (c, x, u, v) in of_ t do
      for slot in [0:t.owners.size] do
        let j := t.owners[slot]!
        let (a, b) := (x.par[2 * slot]!, x.par[2 * slot + 1]!)
        if j < c then starts := starts.modify j ((c, #[a, b, u, v]) :: ·)
        else starts := starts.modify c ((j, #[u, v, a, b]) :: ·)
  return starts

/-- The curves two sheets share, from where a border of either passes the other and from inside. -/
def shared (a b : Skin) (ga gb : Grid) (size : Float) : Array Strand :=
  if !meets ga.lo ga.hi gb.lo gb.hi then #[] else
    let skins := #[a, b]; let grids := #[ga, gb]
    let edges := (seams skins size).map fun t => t.cut skins grids size #[]
    crossing 0 1 a b ga gb size ((startsOf edges 2)[0]!.toArray.map (·.2)) ((startsOf edges 2 (·.tips))[0]!.toArray.map (·.2))

/-- The curves of a shape cut at all their corners, the corners, its size, and for each sheet those
before it that are on one surface with it. -/
def Shape.cutUp (s : Shape) : Array Piece × Array Pt × Float × Array (Array Nat) := Id.run do
  let skins := s.skins
  let rough := (skins.map fun k => Task.spawn fun _ => k.grid 1e300).map Task.get
  let mut lo := rough[0]!.lo; let mut hi := rough[0]!.hi
  for g in rough do lo := lower lo g.lo; hi := upper hi g.hi
  let size := (hi - lo).len / 1.7320508
  let grids := (skins.map fun k => Task.spawn fun _ => k.grid (size / 16)).map Task.get
  let sheets := sheetsOf grids
  let borders := seams skins size
  let mut same : Array (Array Nat) := Array.replicate skins.size #[]
  let mut cut := borders
  if !s.plain.isWhole then
    let on := (borders.map fun t => Task.spawn fun _ => t.onto skins grids size sheets).map Task.get
    -- (Those of one sheet alone, also where they lie on another that it may only touch there.)
    let lonely := (Array.range on.size).filterMap fun i => if borders[i]!.owners.size = 1 then some on[i]! else none
    let passed := passedOf grids lonely
    let edges := (on.map fun t => Task.spawn fun _ => t.cut skins grids size lonely passed).map Task.get
    let starts := (startsOf edges skins.size).map fun l => l.toArray.groupByKey (·.1)
    let tips := (startsOf edges skins.size (·.tips)).map fun l => l.toArray.groupByKey (·.1)
    -- (Further about each than a curve beside it may be.)
    let reach := Boxes.of (on.map fun e => reachOf e.knots (size * 2e-3))
    let mut jobs := #[]; let mut pairs := #[]
    for j in [0:skins.size] do
      let b := grids[j]!
      for i in sheets.meeting b.lo b.hi do
        if i < j then
          let a := grids[i]!
          pairs := pairs.push (i, j, Task.spawn fun _ => twins skins[i]! skins[j]! a b size || twins skins[j]! skins[i]! b a size)
    for (i, j, t) in pairs do
      if t.get then same := same.modify j (·.push i) else
        let l := (starts[i]!.getD j #[]).map (·.2); let l' := (tips[i]!.getD j #[]).map (·.2)
        jobs := jobs.push (Task.spawn fun _ => (crossing i j skins[i]! skins[j]! grids[i]! grids[j]! size l l').map fun t => Task.spawn fun _ =>
          let t := t.cut skins grids size lonely passed
          (t, t.beside (fun p => (reach.about p 0).map (on[·]!)) skins size))
    -- Where a border on a sheet passes another, so does the curve those two share.
    let marks := (edges.flatMap fun t => t.hits.flatMap fun (c, x, u, v) =>
      (Array.range t.owners.size).map fun slot => (t.owners[slot]!, c, x, #[x.par[2 * slot]!, x.par[2 * slot + 1]!], #[u, v])).groupByKey
        fun x => (min x.1 x.2.1, max x.1 x.2.1)
    -- (One that only runs beside borders goes, but for one that another begins or ends at, which would end at nothing.)
    let mut (gone, kept) := ((jobs.map Task.get).flatten.map Task.get).partition (·.2)
    let ends := fun (t : Strand) => if (t.knots[0]!.p - t.knots.back!.p).len < size * 1e-6 then #[] else #[(t.knots[0]!.p, t.knots[0]!.way), (t.knots.back!.p, t.knots.back!.way)]
    for _ in [0:gone.size] do
      let at_ := kept.flatMap fun (t, _) => ends t
      let told := Boxes.ofPlaces (at_.map (·.1))
      let (back, rest) := gone.partition fun (t, _) => (ends t).any fun (p, way) =>
        (told.about p (size * 1e-6)).any (fun i => (at_[i]!.1 - p).len < size * 1e-6) &&
          !(reach.about p 0).any fun i => #[0, 1].any (fun slot => on[i]!.owners.contains t.owners[slot]!) &&
            (let (far, _, q) := on[i]!.off p; far < size * 1e-6 && (way.unit.cross q.way.unit).len < 0.1)
      if back.isEmpty then break
      kept := kept ++ back; gone := rest
    cut := edges ++ kept.map (·.1)
    cut := (cut.map fun t => Task.spawn fun _ => if t.owners.size != 2 then t else
      let (a, b) := (t.owners[0]!, t.owners[1]!)
      (marks.getD (min a b, max a b) #[]).foldl (init := t) fun t (j, _, x, p, q) =>
        t.mark { x with par := if j = a then p ++ q else q ++ p } skins size).map Task.get
    let pals := palsOf same
    let has := fun (l : Array Nat) (j : Nat) => l.contains j || l.any pals[j]!.contains
    -- A corner of one curve on the way of another that is on a sheet with it, or on its twin, is one of that too.
    let met := fun (cut : Array Strand) (from_ : Nat) =>
      let ends := ((cut.extract from_ cut.size).map fun t => Task.spawn fun _ =>
        if t.owners.size < 2 || t.knots.isEmpty then #[] else
          let on := t.owners.extract 0 2 ++ t.hits.map (·.1)
          t.nodes.map fun i => (on, t.owners, t.knots[i]!, t.known skins t.knots[i]! size)).flatMap Task.get
      let places := Boxes.ofPlaces (ends.map fun ((_, _, k, _) : Array Nat × Array Nat × Knot × Float) => k.p)
      let pad : Pt := ⟨size * 1e-3, size * 1e-3, size * 1e-3⟩
      (cut.map fun t => Task.spawn fun _ =>
        let (lo, hi) := boxOf t.knots
        (places.meeting (lo - pad) (hi + pad)).foldl (init := t) fun t i =>
          let (o, own, k, known) := ends[i]!
          -- (On some sheet both are on, if there is one, and not on another layer of each.)
          let is := fun (x : Knot) =>
            let both := (Array.range own.size).filter fun (m : Nat) => t.owners.contains own[m]!
            both.isEmpty || both.any fun (m : Nat) => k.stays own m x t.owners skins size
          if o.any (has t.owners) then t.met k.p size known is else t).map Task.get
    cut := met cut edges.size
    -- A border no other sheet has, over some that are together one face, goes from one to the next where it passes
    -- their borders: a corner of it and of those.
    let laid := ((Array.range edges.size).map fun i => Task.spawn fun _ => Id.run do
      let mut t := cut[i]!
      let mut at_ : Array (Nat × Pt) := #[]
      if t.owners.size != 1 || t.knots.isEmpty then return (t, at_)
      let (lo, hi) := boxOf t.knots
      for j in sheets.meeting lo hi do
        if t.owners.contains j then continue
        let c := t.cutBy skins[j]! grids[j]! size
        if c.nodes.size > t.nodes.size then
          for m in c.nodes do
            let p := (c.knots[m]!).p
            if !t.nodes.any fun n => ((t.knots[n]!).p - p).len < size * 1e-7 then at_ := at_.push (j, p)
          t := c
      return (t, at_)).map Task.get
    let places := laid.flatMap (·.2)
    let boxes := Boxes.ofPlaces (places.map (·.2))
    cut := ((Array.range cut.size).map fun i => Task.spawn fun _ =>
      let t := if i < edges.size then laid[i]!.1 else cut[i]!
      let (lo, hi) := reachOf t.knots (size * 1e-5)
      (boxes.meeting lo hi).foldl (init := t) fun t k =>
        let (j, p) := places[k]!
        if t.owners.contains j then t.met p size (size * 1e-6) else t).map Task.get
    -- (As where a border lies on two sheets just where those cross.)
    let over := edges.filter fun (e : Strand) => e.owners.size > 2
    if same.any (!·.isEmpty) || (cut.extract edges.size cut.size).any (fun (t : Strand) => t.owners.size = 2 &&
        over.any fun (e : Strand) => t.owners.all fun (j : Nat) => e.owners.contains j) then
      -- (What two cross in along a border of one of them, the other its twin, is that border.)
      cut := ((Array.range cut.size).map fun i => Task.spawn fun _ =>
        let t := cut[i]!
        if i < borders.size || t.owners.size != 2 then some t else
          -- (Also by its numbers: from a tip two sheets cross as near their border as that, and are far from it on either.)
          let places := #[0.21, 0.5, 0.83].map fun (x : Float) => t.knots[(x * (t.knots.size - 1).real).round.toUInt64.toNat]!
          let near := (reach.about places[0]!.p 0).map (edges[·]!)
          if near.any fun (e : Strand) => e.owners.size ≥ 2 && t.owners.all (has e.owners) && places.all fun (k : Knot) =>
            let (far, _, q) := e.off k.p
            far < size * 1e-6 && #[0, 1].all fun (m : Nat) => !e.owners.contains t.owners[m]! || k.alike t.owners m q e.owners 1e-2 then none else some t).filterMap Task.get
      cut := (cut.map fun t => Task.spawn fun _ =>
        (t.owners.flatMap fun j => pals[j]!).foldl (init := t) fun t k => if t.owners.contains k then t else t.cutBy skins[k]! grids[k]! size).map Task.get
      cut := met cut 0
  -- Each part between two corners, and its two ends with how well they are known.
  let parts := (cut.mapIdx fun m t => Task.spawn fun _ => (Array.range (t.nodes.size - 1)).map fun i =>
    let l := t.knots.extract t.nodes[i]! (t.nodes[i + 1]! + 1)
    (t, l, decide (m < borders.size), #[l[0]!, l.back!].map fun k => (k.p, if m < borders.size then t.knownBorder skins k size else t.known skins k size))).flatMap Task.get
  let ends := parts.flatMap (·.2.2.2)
  let boxes := Boxes.ofPlaces (ends.map (·.1))
  let mut corners : Array Pt := #[]
  -- The corner each of those is at: the nearest there is yet, if it is near enough.
  let mut ids : Array Nat := #[]
  for (p, known) in ends do
    let mut there := corners.size; let mut far := known
    for k in boxes.about p (1.01 * known) do
      if k < ids.size then
        let d := (p - corners[ids[k]!]!).len
        if d < far then far := d; there := ids[k]!
    if there = corners.size then corners := corners.push p
    ids := ids.push there
  -- Each put where of the places taken for it the least is left to any of the sheets that meet there: where one has its two ways
  -- nearly one, what is off it by little is far along it.
  let at_ := (Array.range ids.size).groupByKey (ids[·]!)
  corners := (corners.mapIdx fun (i : Nat) (p : Pt) => Task.spawn fun _ => Id.run do
    let own := at_.getD i #[]
    if own.all fun (e : Nat) => (ends[e]!.1 - p).len < size * 1e-9 then return p
    let on := own.flatMap fun (e : Nat) => let (t, l, _) := parts[e / 2]!; let k := if e % 2 = 0 then l[0]! else l.back!
      (Array.range t.owners.size).map fun (m : Nat) => (skins[t.owners[m]!]!, k.par[2 * m]!, k.par[2 * m + 1]!)
    let off := fun (p : Pt) => on.foldl (init := 0.0) fun m ((s, u, v) : Skin × Float × Float) =>
      let (u, v) := s.foot p u v; max m (s.at_ u v - p).len
    return (own.foldl (init := (p, off p)) fun best (e : Nat) => let q := ends[e]!.1; let far := off q; if far < best.2 then (q, far) else best).1).map Task.get
  -- (Each with whether it is of a border.)
  let mut todo : Array (Bool × Task Piece) := #[]
  for i in [0:parts.size] do
    let (t, l, border, _) := parts[i]!
    let f := ids[2 * i]!; let e := ids[2 * i + 1]!
    let mut length := 0.0
    for k in [1:l.size] do length := length + ((l[k]!).p - (l[k - 1]!).p).len
    if f = e && length < size * 1e-4 then continue
    todo := todo.push (border, Task.spawn fun _ => ⟨t.owners, t.fine l (size * 1e-8), f, e, t.on⟩)
  -- A border may run over some sheets that are together one face: a part of it on each.
  let pieces := (todo.map fun ((border, p) : Bool × Task Piece) => if s.plain.isWhole || !border then p else p.map fun p => Id.run do
    let n := p.knots.size - 1
    let l := #[n / 2, n / 3, 2 * n / 3, n / 5, 4 * n / 5].map fun i => (p.knots[i]!).p
    let pad : Pt := ⟨size * 1e-7, size * 1e-7, size * 1e-7⟩
    let mut p := p
    for j in sheets.about l[0]! (size * 2e-7) do
      let g := grids[j]!
      if p.owners.contains j || !meets l[0]! l[0]! (g.lo - pad) (g.hi + pad) then continue
      if l.all fun q => (on g skins[j]! q size).isSome then p := (join rough[j]! p j).getD p
    return p).map Task.get
  -- (A border may also lie on two sheets just where those cross, and is found as their crossing again.)
  if !same.any (!·.isEmpty) && !pieces.any (fun (p : Piece) => p.owners.size > 2) then return (pieces, corners, size, same)
  -- Pieces found twice, on one of two such sheets and on the other, are one, on all of them.
  let mut out : Array Piece := #[]
  let mut borders : Array Bool := #[]
  let mut between : Std.HashMap (Nat × Nat) (Array Nat) := {}     -- which there are from one corner to another
  let pals := palsOf same
  for (p, border, _) in pieces.zip todo do
    let ends := (min p.first p.last, max p.first p.last)
    let places := #[0.21, 0.5, 0.83].map fun (x : Float) => p.knots[(x * (p.knots.size - 1).real).round.toUInt64.toNat]!
    let mut found := false
    for i in between.getD ends #[] do
      let q := out[i]!
      -- (Two crossings of the same two are two, however near: where those touch they run through each other. And one is a
      -- border only if it lies on that as a border does on a sheet: by a tip they run as one for a while and are not.)
      let onOne := p.owners.any fun j => !q.owners.contains j
      if (borders[i]! || onOne) &&
        p.owners.all (fun j => q.owners.contains j || pals[j]!.any q.owners.contains) && places.all (fun (x : Knot) => q.has p x (size * if onOne then 1e-6 else 1e-7) size) then
        found := true
        -- (Those only the second is on, with their numbers at the first's knots.)
        let mut q := q
        for j in p.owners do
          if !q.owners.contains j then q := (join rough[j]! q j).getD q
        out := out.set! i q
        break
    if !found then
      let i := out.size
      between := between.alter ends fun l => some ((l.getD #[]).push i)
      out := out.push p; borders := borders.push border
  -- And one on a sheet is on each that is on one surface with it there.
  let all := (out.map fun p => Task.spawn fun _ => Id.run do
    let mut q := p
    for j in p.owners do
      for k in pals[j]! do
        if !q.owners.contains k then
          let m := (q.knots[q.knots.size / 2]!).p
          if (on grids[k]! skins[k]! m size).isSome then q := (join rough[k]! q k).getD q
    return q).map Task.get
  -- Two from one corner to another that are two on some sheet are not one on any other they are on: of as near to each other as a
  -- sheet is looked for, as where a third touches it at a corner, only the nearer to that one is on it.
  let all := (Array.range all.size).map fun (i : Nat) => Id.run do
    let p := all[i]!
    let mut off : Array Nat := #[]
    for j in between.getD (min p.first p.last, max p.first p.last) #[] do
      let q := all[j]!
      if j = i || q.owners.size < 2 then continue
      let x := p.knots[p.knots.size / 2]!
      let (d, l, _) := q.foot x.p size
      if d > size * 2e-7 then continue
      let y := q.knots[l - 1]!; let z := q.knots[l]!
      -- (Of each sheet both are on, its place with the one and the other, and whether it is there by the same numbers.)
      let both := (Array.range p.owners.size).filterMap fun (m : Nat) => (q.owners.findIdx? (· == p.owners[m]!)).map fun (n : Nat) =>
        (m, n, #[0, 1].all fun (c : Nat) => let a := y.par[2 * n + c]!; let b := z.par[2 * n + c]!
          x.par[2 * m + c]! ≥ min a b - 1e-3 && x.par[2 * m + c]! ≤ max a b + 1e-3)
      if both.all (·.2.2) then continue
      let far := fun (p : Piece) (m : Nat) => let x := p.knots[p.knots.size / 2]!
        ((skins[p.owners[m]!]!).at_ x.par[2 * m]! x.par[2 * m + 1]! - x.p).len
      for (m, n, one) in both do
        let a := far p m; let b := far q n
        if one && !off.contains m && (a > b || a == b && i > j) then off := off.push m
    if off.isEmpty || p.owners.size < off.size + 2 then return p
    let keep := (Array.range p.owners.size).filter (!off.contains ·)
    let less := fun (x : Knot) => { x with par := keep.flatMap fun (m : Nat) => #[x.par[2 * m]!, x.par[2 * m + 1]!] }
    -- (What tells it between two knots is by the first two.)
    let on := if off.any (· < 2) then fun _ _ _ => none else fun (a b : Knot) (t : Float) =>
      (p.on a b t).map fun x => if x.par.size = 2 * p.owners.size then less x else x
    return { p with owners := keep.map (p.owners[·]!), knots := p.knots.map less, on }
  return (all, corners, size, same)
where
  on (g : Grid) (s : Skin) (p : Pt) (size : Float) (sure : Bool := false) : Option (Float × Float) := Id.run do
    let near := size * 1e-7
    -- (Off a plane it is soon told.)
    if let .plane o z := s.form then
      if ((p - o).dot z.unit).abs > 2 * near then return none
    let mut best : Option Patch := none; let mut far := 1e300
    -- (One known to be on it, but off all of these by a hair, is looked for from the nearest.)
    let l := g.tree.get.about p near
    let l : Array Nat := if sure && l.isEmpty then Array.range g.cells.size else l
    for i in l do
      let c := g.cells[i]!
      let d := (c.p - p).len
      if d < far then far := d; best := some c
    let some c := best | return none
    for (f, h) in g.starts c p do
      let (u, v) := s.foot p f h
      if (s.at_ u v - p).len < near then return some (u, v)
    return none
  -- (None if some of it is not on that: one that only begins there goes off it.)
  join (g : Grid) (q : Piece) (k : Nat) : Option Piece := do
    let s := s.skins[k]!
    let size := 1.0
    let knots ← q.knots.mapM fun x => (on g s x.p (size * 1e3) true).map fun (u, v) => { x with par := x.par.push u |>.push v }
    return { q with owners := q.owners.push k, knots }

/-! ### A part that goes round -/

/-- Of a solid made as a part that goes round, that part by itself. -/
def Shape.onePart (s : Shape) : Shape :=
  match s.plain, s.skins[s.skins.size - 2]?.map (·.form), s.skins.back?.map (·.form) with
  | .part _, some (Form.plane o a), some (Form.plane _ b) =>
    { s with side := fun p => let d := p - o; let far := max (d.dot a) (d.dot b); if far > 0 then far else max far (s.side p) }
  | _, _, _ => s

/-- Without the faces that are nothing but what two corners were joined over: two edges round one, from the same corner to the same,
that are nowhere further apart than their own ends are where they were taken for one. The two are one edge, on the sheets of both. -/
def Net.mended (n : Net) : Net := Id.run do
  let mut n := n
  for i in (Array.range n.faces.size).reverse do
    let #[#[a, b]] := (n.faces[i]!).loops | continue
    let p := n.pieces[a.piece]!; let q := n.pieces[b.piece]!
    if a.piece = b.piece || p.first = p.last || a.fwd == b.fwd && p.first != q.last || a.fwd != b.fwd && p.first != q.first then continue
    let like : Bool := p.first = q.first
    let own := if like then q.knots else q.knots.reverse
    let wide := max ((p.knots[0]!).p - (own[0]!).p).len ((p.knots.back!).p - own.back!.p).len
    if wide < n.size * 1e-9 || p.knots.any (fun (x : Knot) => q.off x.p n.size > 1.01 * wide) then continue
    let more := (Array.range q.owners.size).filter fun (m : Nat) => !p.owners.contains q.owners[m]!
    let knots := p.knots.map fun (x : Knot) =>
      let (_, l, t) := q.foot x.p n.size; let y := q.knots[l - 1]!; let z := q.knots[l]!
      { x with par := more.foldl (init := x.par) fun par (m : Nat) =>
        let at_ := fun (c : Nat) => y.par[2 * m + c]! * (1 - t) + z.par[2 * m + c]! * t
        let (u, v) := (n.skins[q.owners[m]!]!).foot x.p (at_ 0) (at_ 1)
        par.push u |>.push v }
    let owners := p.owners ++ more.map (q.owners[·]!)
    let uses := fun (e : Use) => if e.piece != b.piece then e else
      { e with piece := a.piece, slot := (owners.findIdx? (· == e.skin)).getD 0, fwd := e.fwd == like }
    n := { n with
      pieces := n.pieces.set! a.piece { p with owners, knots }
      faces := (n.faces.eraseIdx! i).map fun (f : Face) => { f with loops := f.loops.map (·.map uses) } }
  return n

/-- The edges told by `those` that go on over a corner no other edge comes to, made one with what goes on there: some sheet
crosses them there that has no face about it. -/
def Net.joined (n : Net) (those : Piece → Bool) : Net := Id.run do
  let mut used := Array.replicate n.pieces.size false
  for f in n.faces do for l in f.loops do for e in l do used := used.set! e.piece true
  let mut ends : Array (Array Nat) := Array.replicate n.corners.size #[]
  for i in [0:n.pieces.size] do
    if used[i]! then
      let p := n.pieces[i]!
      ends := (ends.modify p.first (·.push i)).modify p.last (·.push i)
  let mut pieces := n.pieces
  let mut gone := Array.replicate n.pieces.size false
  for c in [0:ends.size] do
    let #[i, j] := ends[c]! | continue
    let p := pieces[i]!; let q := pieces[j]!
    if i = j || !those p || p.owners != q.owners then continue
    -- (The first keeps its way, so whatever goes along it goes as it did.)
    let after : Bool := p.last = c
    let q : Piece := if (if after then q.first else q.last) = c then q else
      { q with knots := q.knots.reverse.map fun (k : Knot) => { k with way := -k.way }, first := q.last, last := q.first }
    let (a, b) := if after then (p, q) else (q, p)
    let x := (a.knots.back!).way; let y := (b.knots[0]!).way
    if !(x.dot y > 0 && (x.cross y).len < 1e-5) then continue
    let on := fun (k l : Knot) (t : Float) =>
      let m := k.p.mix l.p 0.5
      if a.off m n.size ≤ b.off m n.size then a.on k l t else b.on k l t
    pieces := pieces.set! i { owners := p.owners, knots := a.knots.pop ++ b.knots, first := a.first, last := b.last, on }
    gone := gone.set! j true
    ends := ends.modify (if after then b.last else a.first) (·.map fun (k : Nat) => if k = j then i else k)
  return { n with pieces, faces := n.faces.map fun (f : Face) =>
    { f with loops := f.loops.map fun (l : Array Use) => l.filter fun (e : Use) => !gone[e.piece]! } }

/-- A part between two flat walls, its last two sheets, `n` times round the axis they begin at: the second is the first a
turn on. What is worked out of the part is all there is: the faces on the walls fall away, and each edge on the second is
the one on the first, with the sheets of both. If one has none, or the solid as `side` tells it is not the same a turn on,
there is no such solid, and none is made. -/
def Net.goneRound (net : Net) (side : Pt → Float) (n : Nat) : Except String Net := do
  let first := net.skins.size - 2; let last := first + 1
  let wall := net.skins[first]!
  -- (What crosses an edge on the one wall and has no face there need not on the other.)
  let net := net.joined fun (p : Piece) => p.owners.contains first || p.owners.contains last
  let o := wall.at_ 0 0; let z := (wall.at_ 0 1 - o).unit
  let way := fun ((c, e) : Float × Float) (d : Pt) => let h := z.smul (d.dot z); let x := d - h; h + x.smul c + (z.cross x).smul e
  let put := fun (t : Float × Float) (p : Pt) => o + way t (p - o)
  let back := fun ((c, e) : Float × Float) => (c, -e)
  let turns : Array (Float × Float) := (Array.range n).map fun (k : Nat) => let a := 2 * pi * k.real / n.real; (a.cos, a.sin)
  if n < 2 then throw "a part that goes round once"
  let one := turns[1]!; let near := net.size * 1e-6
  -- Looked at a little off every sheet with a face.
  let same := (net.faces.mapIdx fun (i : Nat) (f : Face) => Task.spawn fun _ =>
    let s := net.skins[f.skin]!; let t := turns[1 + i % (n - 1)]!
    (#[(0.31, 0.57), (0.68, 0.23)] : Array (Float × Float)).all fun (u, v) => (#[1e-2, -1e-2] : Array Float).all fun (h : Float) =>
      let p := s.at_ u v + (s.normal u v).unit.smul (h * net.size)
      (side p < 0 : Bool) == (side (put t p) < 0 : Bool)).all fun (t : Task Bool) => t.get
  if !same then throw "a part that goes round, of a solid that is not the same all round"
  let faces := net.faces.filter fun (f : Face) => f.skin < first
  let mut used := Array.replicate net.pieces.size false
  for f in faces do for l in f.loops do for e in l do used := used.set! e.piece true
  let seen := used
  let on := fun (j : Nat) => (Array.range net.pieces.size).filter fun (i : Nat) => seen[i]! && net.pieces[i]!.owners.contains j
  let starts := on first
  -- Of each edge on the second wall, which on the first it is and whether that runs the other way; of each corner there, which.
  let mut to : Array (Option (Nat × Bool)) := Array.replicate net.pieces.size none
  let mut corner : Array (Option Nat) := Array.replicate net.corners.size none
  -- For those on the first, what comes to them from the part before: each sheet by its place with that edge, and its
  -- numbers along this one.
  let mut more : Array (Array (Nat × Nat × Array (Float × Float))) := Array.replicate net.pieces.size #[]
  for i in on last do
    let p := net.pieces[i]!
    let m := p.knots[p.knots.size / 2]!
    if p.owners.contains first then throw s!"an edge along the axis a part goes round, about {repr m.p}"
    let at_ := put (back one) m.p; let goes := way (back one) m.way
    let a := put (back one) net.corners[p.first]!; let b := put (back one) net.corners[p.last]!
    let found := starts.findSome? fun (j : Nat) =>
      let q := net.pieces[j]!
      let k := q.knots.foldl (init := q.knots[0]!) fun (k l : Knot) => if (l.p - at_).len < (k.p - at_).len then l else k
      let flip : Bool := k.way.dot goes < 0
      let (c, d) := if flip then (q.last, q.first) else (q.first, q.last)
      if (net.corners[c]! - a).len < near && (net.corners[d]! - b).len < near && q.off at_ net.size < near then some (j, flip, c, d) else none
    let some (j, flip, c, d) := found | throw s!"what comes to one wall of a part does not go on from the other, about {repr m.p}"
    to := to.set! i (some (j, flip))
    corner := (corner.set! p.first (some c)).set! p.last (some d)
    for slot in [0:p.owners.size] do
      let s := p.owners[slot]!
      if s ≥ first then continue
      let pars := net.pieces[j]!.knots.map fun (x : Knot) =>
        let y := put one x.p
        let k := p.knots.foldl (init := p.knots[0]!) fun (k l : Knot) => if (l.p - y).len < (k.p - y).len then l else k
        net.skins[s]!.foot y k.par[2 * slot]! k.par[2 * slot + 1]!
      more := more.modify j (·.push (slot, s, pars))
  -- All parts, what each has by its own number and the part's. (A corner on the axis is one for all.)
  let (ns, np, nc) := (net.skins.size, net.pieces.size, net.corners.size)
  let cornerOf := fun (k c : Nat) =>
    if ((net.corners[c]! - o).cross z).len < near then c else match corner[c]! with
      | some d => (k + 1) % n * nc + d
      | none => k * nc + c
  let parts := (Array.range n).zip turns
  let skins : Array Skin := parts.flatMap fun ((_, t) : Nat × Float × Float) => net.skins.map fun (s : Skin) => (⟨fun u v => put t (s.at_ u v), s.form.map (put t)⟩ : Skin)
  let pieces : Array Piece := parts.flatMap fun ((k, t) : Nat × Float × Float) => net.pieces.mapIdx fun (i : Nat) (p : Piece) =>
    if !seen[i]! then p else
      let turned := fun (t : Float × Float) (x : Knot) => { x with p := put t x.p, way := way t x.way }
      { owners := p.owners.map (· + k * ns) ++ more[i]!.map fun ((_, s, _) : Nat × Nat × Array (Float × Float)) => s + (k + n - 1) % n * ns
        knots := p.knots.mapIdx fun (l : Nat) (x : Knot) =>
          { turned t x with par := more[i]!.foldl (init := x.par) fun (a : Array Float) (_, _, pars) => (a.push pars[l]!.1).push pars[l]!.2 }
        first := cornerOf k p.first, last := cornerOf k p.last
        -- (Between its knots it has its place, and its own sheets' numbers only.)
        on := fun (a b : Knot) (x : Float) => (p.on (turned (back t) a) (turned (back t) b) x).map (turned t) }
  let faces : Array Face := (Array.range n).flatMap fun (k : Nat) => faces.map fun (f : Face) =>
    { skin := f.skin + k * ns, out := f.out, loops := f.loops.map fun (l : Array Use) => l.map fun (e : Use) =>
        match to[e.piece]! with
        | some (j, flip) =>
          let slot := net.pieces[j]!.owners.size + ((more[j]!.findIdx? fun x => x.1 = e.slot).getD 0)
          { e with piece := (k + 1) % n * np + j, skin := e.skin + k * ns, slot, fwd := e.fwd != flip }
        | none => { e with piece := k * np + e.piece, skin := e.skin + k * ns } }
  -- Every edge has as many faces one way along it as the other.
  let mut over : Array Int := Array.replicate pieces.size 0
  for f in faces do for l in f.loops do for e in l do over := over.modify e.piece (· + if e.fwd then 1 else -1)
  if let some i := over.findIdx? (· != 0) then
    throw s!"a side open between two parts, about {repr (pieces[i]!.knots[pieces[i]!.knots.size / 2]!).p}"
  return ⟨skins, pieces, parts.flatMap fun ((_, t) : Nat × Float × Float) => net.corners.map (put t), faces, net.size⟩

def Shape.net (s : Shape) : Except String Net := do
  let skins := s.skins
  let (pieces, corners, size, same) := s.cutUp
  if s.plain.isWhole then
    let faces ← wholes skins pieces
    let net := (⟨skins, pieces, corners, faces, size⟩ : Net).mended
    let v : Float := (faces.map fun f => Task.spawn fun _ => net.third f (corners[0]?.getD ⟨0, 0, 0⟩)).foldl (fun (v : Float) t => v + t.get) 0
    if v > 0 then return net
    return { net with faces := faces.map fun f => { f with out := !f.out, loops := f.loops.map fun l => (l.map fun e => { e with out := !e.out, fwd := !e.fwd }).reverse } }
  -- (Each made once it is asked for.)
  let rough := skins.map fun k => Thunk.mk fun _ => k.grid 1e300
  let grids := fun (i : Nat) => rough[i]!.get
  let side := s.onePart.side
  let (uses, open_) := usesOf skins side pieces corners.size size same grids
  let all ← settled skins pieces corners.size size uses open_ grids
  let own := all.groupByKey fun e => (e.skin, e.out)
  let faces ← ((Array.range skins.size).flatMap fun j => #[true, false].map fun out => Task.spawn fun _ =>
    facesOf skins pieces j out (own.getD (j, out) #[])).mapM fun t => t.get
  let faces := faces.flatten
  if faces.isEmpty then throw "nothing is left of it"
  let net := (⟨skins, pieces, corners, faces, size⟩ : Net).mended
  if let .part n := s.plain then net.goneRound s.side n else return net

/-- What there is about a place, for finding what went wrong there. -/
def Shape.about (s : Shape) (p : Pt) (r : Float) : String := Id.run do
  let s := s.onePart
  let (pieces, corners, size, same) := s.cutUp
  let mut out := s!"same {(same.mapIdx fun i l => (i, l)).filter fun x => !x.2.isEmpty}\n" ++ s!"size {size}, {s.skins.size} sheets, {pieces.size} pieces, {corners.size} corners\n"
  for i in [0:corners.size] do
    if (corners[i]! - p).len < r then out := out ++ s!"corner {i} {repr corners[i]!}\n"
  for i in [0:s.skins.size] do
    let k := s.skins[i]!
    for c in (k.grid 1e300).cells do
      let (u, v) := k.foot p c.u c.v
      if (k.at_ u v - p).len < 1e-6 * size then
        out := out ++ s!"sheet {i} at {u}, {v}, looking {repr (k.normal u v).unit}: {repr (k.at_ 0 0)} {repr (k.at_ 1 0)} {repr (k.at_ 0 1)} {repr (k.at_ 1 1)}\n"; break
  let near := besides pieces corners.size size
  let uses := (usesOf s.skins s.side pieces corners.size size same).1.groupByKey (·.piece)
  for i in [0:pieces.size] do
    let e := pieces[i]!
    if e.knots.any fun k => (k.p - p).len < r then
      let u := (uses.getD i #[]).map fun (u : Use) => (u.skin, u.out, u.fwd)
      out := out ++ s!"{e.owners}: {e.first} {repr e.knots[0]!.p} to {e.last} {repr e.knots.back!.p} of {e.knots.size}: {u} {e.knots[0]!.par} {e.knots.back!.par} {(Array.range e.owners.size).map fun slot =>
        let l := looksOf s.skins s.side e size same near[i]!; #[0, 1, 2].map fun i => (l.see slot true i, l.see slot false i)}\n"
  return out

/-! ### Written as STEP -/
open Step (W put ref refs tf)

def frame (o z : Pt) (x : Pt := z.across) : W Nat := do
  let d ← put ("DIRECTION(''," ++ triple z ++ ")")
  let e ← put ("DIRECTION(''," ++ triple x ++ ")")
  put ("AXIS2_PLACEMENT_3D(''," ++ ref (← point o) ++ "," ++ ref d ++ "," ++ ref e ++ ")")

/-- An ellipse: its middle and its half axes. -/
structure Oval where
  o : Pt
  a : Pt
  b : Pt

/-- How far a place is from an ellipse's plane and, about, from it there. -/
def Oval.off (e : Oval) (p : Pt) : Float :=
  let w := p - e.o; let x := w.dot e.a / e.a.dot e.a; let y := w.dot e.b / e.b.dot e.b
  let slope := (x * x / e.a.dot e.a + y * y / e.b.dot e.b).sqrt
  max (w.dot (e.a.cross e.b).unit).abs ((x * x + y * y - 1).abs / (2 * slope + 1e-300))

/-- The ellipse some places lie on, if they do: by the conic through five of them. -/
def ovalOf (l : Array Pt) (tol : Float) : Option Oval := do
  let n := l.size
  if n < 6 then none
  let at_ := fun (k : Nat) => l[k * (n - 1) / 5]!
  let o := at_ 0; let x := (at_ 2 - o).unit; let z := ((at_ 2 - o).cross (at_ 4 - o)).unit; let y := z.cross x
  let far := l.foldl (fun m p => max m (p - o).len) 0
  let row := fun (k : Nat) => let w := (at_ k - o).smul (1 / far); let a := w.dot x; let b := w.dot y; #[a * a, a * b, b * b, a, b]
  -- (Through the first: none but a number over for one of them, so the one of the fourth is 1 or that of the fifth.)
  let c ← [3, 4].findSome? fun one => (solve ((Array.range 4).map fun k =>
      let r := row (k + 1); ((r.eraseIdxIfInBounds one).push (-r[one]!)))).map fun c => c.insertIdxIfInBounds one 1
  let (a, b, c, d, e) := (c[0]!, c[1]!, c[2]!, c[3]!, c[4]!)
  let det := 4 * a * c - b * b
  if !(det > 0) then none
  let mx := (b * e - 2 * c * d) / det; let my := (b * d - 2 * a * e) / det
  let k := -(d * mx + e * my) / 2       -- what the squares come to about the middle
  let t := Float.atan2 b (a - c) / 2
  let half := fun (t : Float) => let u := t.cos; let v := t.sin; (k / (a * u * u + b * u * v + c * v * v)).sqrt * far
  let way := fun (t : Float) => x.smul t.cos + y.smul t.sin
  let (p, q) := (half t, half (t + pi / 2))
  let mid := o + x.smul (mx * far) + y.smul (my * far)
  let oval : Oval := if p ≥ q then ⟨mid, (way t).smul p, (way (t + pi / 2)).smul q⟩ else ⟨mid, (way (t + pi / 2)).smul q, (way t).smul p⟩
  if l.all fun p => oval.off p < tol then some oval else none

/-- Whether a piece that has its knots on a curve runs along it between them too, its way there `way`: two curves through
the same places part by no more between them than by how much their ways differ there, times how far apart those are. -/
def Piece.along (p : Piece) (way : Pt → Pt) (tol : Float) : Bool :=
  (Array.range p.knots.size).all fun i =>
    let x := p.knots[i]!
    let far := max (if i = 0 then 0 else (x.p - p.knots[i - 1]!.p).len) (if i + 1 < p.knots.size then (p.knots[i + 1]!.p - x.p).len else 0)
    let w := (way x.p).unit
    w.dot x.way > 0 && (w.cross x.way).len * far < tol

/-- How near a curve has to be to a plain one with so many freedoms to be told as that: within `tol` if one that bends as
much would be further off it somewhere on its length, by its next term. A shorter one is near some circle whatever it is,
and has to be as near as a polynomial would be put to it. -/
def enough (free : Nat) (long turn tol : Float) : Float :=
  let next := if free = 3 then 1 / 27 else 1 / 3000
  if long * turn ^ (free.toFloat - 1) * next > tol then tol else tol * 1e-2

/-- The ellipse an edge runs along, if it does, with the axis it goes round to the left of. -/
def Piece.oval (p : Piece) (tol : Float) : Option (Oval × Pt) := do
  let turn := (Array.range (p.knots.size - 1)).foldl (init := 0) fun d i => d + ((p.knots[i + 1]!).way.cross (p.knots[i]!).way).len
  let tol := enough 5 p.length turn tol
  let e ← ovalOf (p.knots.map (·.p)) tol
  let on := fun (x : Pt) => let w := x - e.o
    e.b.smul (w.dot e.a / e.a.dot e.a) - e.a.smul (w.dot e.b / e.b.dot e.b)
  let sign := if (on p.knots[0]!.p).dot p.knots[0]!.way > 0 then 1.0 else -1
  if p.along (fun x => (on x).smul sign) tol then some (e, (e.a.cross e.b).unit.smul sign) else none

/-- The part of an ellipse a curve runs along, as a spline with weights, which is that very part. -/
def Oval.arc (e : Oval) (f : Path) : W Nat := do
  let at_ := fun (t : Float) => let w := f t - e.o; Float.atan2 (w.dot e.b / e.b.dot e.b) (w.dot e.a / e.a.dot e.a)
  -- How far round it goes, by small steps.
  let gone := (Array.range 40).foldl (init := 0.0) fun s i =>
    let d := at_ ((i.real + 1) / 40) - at_ (i.real / 40); s + (if d > pi then d - 2 * pi else if d < -pi then d + 2 * pi else d)
  let n := (gone.abs / (pi / 2) - 1e-9).ceil.toUInt64.toNat
  let h := gone / (2 * n.real); let from_ := at_ 0
  let l := (Array.range (2 * n + 1)).map fun i =>
    let t := from_ + h * i.real; let w := if i % 2 = 0 then 1 else h.cos
    (e.o + (e.a.smul t.cos + e.b.smul t.sin).smul (1 / w), w)
  let poles ← l.mapM fun (p, _) => point p
  let knots := (List.range (n + 1))
  let row := fun (l : List String) => "(" ++ String.intercalate "," l ++ ")"
  put ("(BOUNDED_CURVE()B_SPLINE_CURVE(2," ++ refs poles.toList ++ ",.UNSPECIFIED.,.F.,.F.)B_SPLINE_CURVE_WITH_KNOTS(" ++
    row (knots.map fun i => if i = 0 || i = n then "3" else "2") ++ "," ++ row (knots.map fun i => dec i.real) ++
    ",.UNSPECIFIED.)CURVE()GEOMETRIC_REPRESENTATION_ITEM()RATIONAL_B_SPLINE_CURVE(" ++ row (l.toList.map fun (_, w) => dec w) ++
    ")REPRESENTATION_ITEM(''))")

/-- Curves each from where the last ends, as one. -/
def inRow (l : Array Path) : Path := fun t =>
  let x := t * l.size.real; let i := min (l.size - 1) x.floor.toUInt64.toNat; l[i]! (x - i.real)

/-- The same as written: an ellipse or a circle where they run along one (all of it if `whole`
allows that, and the part else), or polynomials, or such as follow them. -/
def writeLine (l : Array Path) (tol : Float) (whole : Oval → Bool) : W Nat := do
  let all := inRow l
  let poles := l.map (·.poles tol)
  if !poles.all (·.any (·.size = 2)) then
    if let some e := ovalOf ((Array.range 41).map fun i => all (i.real / 40)) tol then
      if !whole e then return ← e.arc all
      let f ← frame e.o (e.a.cross e.b).unit e.a.unit
      return ← if (e.a.len - e.b.len).abs < tol then put ("CIRCLE(''," ++ ref f ++ "," ++ dec e.a.len ++ ")")
        else put ("ELLIPSE(''," ++ ref f ++ "," ++ dec e.a.len ++ "," ++ dec e.b.len ++ ")")
  let parts := (l.zip poles).flatMap fun (f, p) => match p with
    | some p => #[p]
    | none => fit (fun a b t => some (f ((a + (b - a) * t) / 1024))) tol 0 1024
  putChain parts tol

/-- What a line draws along a way, or turned about an axis: `z`, through `o`. `like`: whether the sheet's own way out is that
of one that goes along the line, and then the way or round. -/
structure Drawn where
  turned : Bool
  o : Pt
  z : Pt
  line : Path
  like : Bool
  /-- whether the sheet's second number goes along the line, and the part of that its face covers -/
  second : Bool := false
  lo : Float := 0
  hi : Float := 1
instance : Inhabited Drawn := ⟨{ turned := false, o := default, z := default, line := fun _ => default, like := false }⟩

/-- A place as it is on the line: square across the way, or how far from the axis and along it. -/
def Drawn.flat (d : Drawn) (p : Pt) : Pt :=
  let w := p - d.o; let h := w.dot d.z; let e := w - d.z.smul h
  if d.turned then ⟨e.len, h, 0⟩ else e
/-- And back, for one about an axis as far round as its own line is. -/
def Drawn.put (d : Drawn) (p : Pt) : Pt :=
  if d.turned then
    let w := d.line 0.4 - d.o; d.o + (w - d.z.smul (w.dot d.z)).unit.smul p.x + d.z.smul p.y
  else d.o + p

/-- How a sheet is drawn, if it is, by one of its own lines. -/
def Skin.drawn (s : Skin) (tol : Float) : Option Drawn := Id.run do
  let steps := (Array.range 49).map fun i => ((i / 7).real / 6, (i % 7).real / 6)
  for other in [false, true] do
    let at_ := fun (u v : Float) => if other then s.at_ v u else s.at_ u v
    let rate := at_ 0.401 0.4 - at_ 0.399 0.4
    let try_ := fun (turned : Bool) (o z : Pt) (across : Pt) => Id.run do
      let d : Drawn := { turned, o, z, line := fun t => at_ t 0, like := (s.normal 0.4 0.4).dot across > 0, second := other }
      return if steps.all fun (u, v) => (d.flat (at_ u v) - d.flat (at_ u 0)).len < tol then some d else none
    let way := (at_ 0.5 1 - at_ 0.5 0).unit
    if let some d := try_ false ⟨0, 0, 0⟩ way (rate.cross way) then return some d
    if let some (c, z, _) := circleOf (at_ 0.5 0) (at_ 0.5 0.3) (at_ 0.5 0.7) tol then
      if let some d := try_ true c z ((z.cross (at_ 0.4 0.4 - c)).cross rate) then return some d
  return none

/-- How far along the line a face goes: to the end of it, unless that is at a corner. -/
def Drawn.over (d : Drawn) (pieces : Array Piece) (f : Face) : Drawn :=
  let l := f.loops.flatten.map fun e => (pieces[e.piece]!).knots.map fun k => k.par[2 * e.slot + if d.second then 1 else 0]!
  let least := fun (f : Float → Float) =>
    let x := l.foldl (fun m k => k.foldl (fun m x => min m (f x)) m) 1
    if x > 1e-6 && l.any (fun k => min (f k[0]!) (f k.back!) < x + 1e-9) then x else 0
  { d with lo := least id, hi := 1 - least fun x => 1 - x }

/-- The lines of some sheets drawn one way, each once, in a row from end to end and no further than their faces go, the
first's own the way it goes; none if they do not make such a row. -/
def Drawn.row (l : Array Drawn) (tol : Float) : Option (Array Path) := Id.run do
  let a := l[0]!
  let near := fun (p q : Pt) => (p - q).len < tol
  let turn := fun ((f, lo, hi) : Path × Float × Float) => ((fun t => f (1 - t), 1 - hi, 1 - lo) : Path × Float × Float)
  -- (The same line, and the next, have an end by one of its ends.)
  let boxes := Boxes.ofPlaces (l.flatMap fun d => #[a.flat (d.line 0), a.flat (d.line 1)])
  let mut lines : Array (Path × Float × Float) := #[]
  let mut which : Array Nat := #[]     -- the line of each
  for d in l do
    let f : Path × Float × Float := (fun t => a.flat (d.line t), d.lo, d.hi)
    let same := fun (g : Path) => #[0.0, 0.3, 0.7, 1].all fun (t : Float) => near (g t) (a.flat (d.line t))
    let near_ := ((boxes.about (a.flat (d.line 0)) (2 * tol)).filter (· / 2 < which.size)).map fun k => which[k / 2]!
    match near_.find? (fun i => same lines[i]!.1), near_.find? (fun i => same (turn lines[i]!).1) with
    | some i, _ => which := which.push i; lines := lines.modify i fun (g, lo, hi) => (g, min lo d.lo, max hi d.hi)
    | _, some i => which := which.push i; lines := lines.modify i fun (g, lo, hi) => (g, min lo (1 - d.hi), max hi (1 - d.lo))
    | none, none => which := which.push lines.size; lines := lines.push f
  -- On from the first's end, and then back from its beginning.
  let boxes := Boxes.ofPlaces (lines.flatMap fun f => #[f.1 0, f.1 1])
  let mut row := #[lines[0]!]; let mut left := (Array.replicate lines.size true).set! 0 false
  for back in [false, true] do
    for _ in [0:lines.size] do
      let tip := if back then (row[0]!).1 0 else (row.back!).1 1
      let some i := ((boxes.about tip (2 * tol)).map (· / 2)).find? fun i =>
        left[i]! && (near tip ((lines[i]!).1 0) || near tip ((lines[i]!).1 1)) | break
      let f := lines[i]!; left := left.set! i false
      if back then row := #[if near tip (f.1 1) then f else turn f] ++ row
      else row := row.push (if near tip (f.1 0) then f else turn f)
  if left.any id then return none
  let round := near ((row[0]!).1 0) ((row.back!).1 1)
  return some (row.mapIdx fun i (f, lo, hi) =>
    let lo := if i = 0 && !round then lo else 0; let hi := if i + 1 = row.size && !round then hi else 1
    fun t => a.put (f (lo + (hi - lo) * t)))

/-- A sheet over the part of it between two numbers each way: in as few points as a polynomial takes, if it is one both
ways, which are those it was made of if that is all of it; any other by splines through it, on patches as small as it
takes. -/
def Skin.patched (s : Skin) (u0 u1 v0 v1 tol : Float) : Except String Splined := do
  let lines := (Array.range 7).map fun j => j.real / 6
  -- (All of a side that the face comes near the end of, so that a sheet used whole is as it was made.)
  let (u0, v0) := (if u0 < 0.01 then 0 else u0, if v0 < 0.01 then 0 else v0)
  let (u1, v1) := (if u1 > 0.99 then 1 else u1, if v1 > 0.99 then 1 else v1)
  let at_ := fun (u v : Float) => s.at_ (u0 + (u1 - u0) * u) (v0 + (v1 - v0) * v)
  let plain := fun (f : Float → Float → Pt) => (lines.mapM fun v => Path.poles (f · v) tol).map (·.foldl (fun d p => max d (p.size - 1)) 1)
  let whole := match plain at_, plain fun v u => at_ u v with | some d, some e => some (d, e) | _, _ => none
  -- (Twice as many parts until they follow it, or no closer: then that is all it is known to.)
  let count := fun (f : Float → Float → Pt) => Id.run do
    let off := fun (n : Nat) => lines.foldl (init := 0.0) fun m v => (Array.range n).foldl (init := m) fun m i =>
      max m (strays usual ((spots usual).map fun t => f ((i.real + t) / n.real) v))
    let mut n := 1; let mut far := off 1
    for _ in [0:7] do
      if far < tol then break
      let next := off (2 * n)
      if far < 1e3 * tol && next > far / 4 then break
      n := 2 * n; far := next
    return n
  let (du, dv) := whole.getD (usual, usual)
  let (nu, nv) := if whole.isSome then (1, 1) else (count at_, count fun v u => at_ u v)
  if nu * nv > 8192 then throw "a sheet too crumpled to write"
  let places := fun (d n : Nat) => (Array.range (d * n + 1)).map fun i =>
    if i = d * n then 1 else ((i / d).real + node d (i % d)) / n.real
  let vs := places dv nv
  let pts := (places du nu).map fun u => vs.map (at_ u)
  -- Heights one way, then the other.
  let turn := fun (l : Array Pt) (d n : Nat) =>
    (Array.range n).foldl (fun out i => out ++ (through (l.extract (d * i) (d * i + d + 1))).extract 1 (d + 1)) #[l[0]!]
  let rows := pts.map fun l => turn l dv nv
  return ⟨du, dv, nu, nv, (u0, u1), (v0, v1), (Array.range (dv * nv + 1)).map fun j => turn (rows.map (·[j]!)) du nu⟩

/-! ### Sheets that are one spline -/

/-- A sheet in its place among others: which it is, how it is turned there, and its points so. -/
structure Cell where
  skin : Nat
  turn : Turn
  net : Splined
deriving Inhabited

/-- Sheets side by side in rows with no gaps, each of which goes on as the one before it in its row and as the one under it
came, as many times as fast as its column is wider and its row higher than those; or, from one column to the next all the way
up, only smoothly (`Splined.runsOn`). -/
structure Quilt where
  cells : Array (Array Cell)
  wide : Array Float
  high : Array Float
deriving Inhabited

/-- Turned a quarter round. -/
def Quilt.quarter (q : Quilt) : Quilt :=
  let n := q.wide.size
  { cells := (Array.range n).map fun (i : Nat) => q.cells.map fun (row : Array Cell) => let c := row[n - 1 - i]!
      (⟨c.skin, c.turn.quarter, c.net.turned ⟨true, false, true⟩⟩ : Cell)
    wide := q.high, high := q.wide.reverse }

/-- Turned over, its first row the last. -/
def Quilt.over (q : Quilt) : Quilt :=
  { q with
    cells := q.cells.reverse.map fun (row : Array Cell) => row.map fun (c : Cell) =>
      (⟨c.skin, { c.turn with second := !c.turn.second }, c.net.turned ⟨false, false, true⟩⟩ : Cell)
    high := q.high.reverse }

/-- Every way it can lie. -/
def Quilt.ways (q : Quilt) : Array Quilt :=
  let l := (Array.range 3).foldl (init := #[q]) fun (l : Array Quilt) (_ : Nat) => l.push l.back!.quarter
  l ++ l.map (·.over)

/-- With another after it, if each of its rows runs on into one of that, as high beside the others there as here. -/
def Quilt.onto (a b : Quilt) (tol : Float) : Option Quilt := do
  guard (b.high.size = a.high.size)
  guard ((a.high.zip b.high).all fun ((x, y) : Float × Float) => decide ((y * a.high[0]! - x * b.high[0]!).abs < 1e-7 * x * b.high[0]!))
  let own : Array Nat := a.cells.flatMap fun (row : Array Cell) => row.map (·.skin)
  guard (b.cells.all fun (row : Array Cell) => row.all fun (c : Cell) => !own.contains c.skin)
  let rows := a.cells.zip b.cells
  let fast : Array Float ← rows.mapM fun ((l, r) : Array Cell × Array Cell) => l.back!.net.runsOn (r[0]!).net tol
  let k := a.wide.back! * fast[0]! / b.wide[0]!
  return { cells := rows.map (fun ((l, r) : Array Cell × Array Cell) => l ++ r), wide := a.wide ++ b.wide.map (· * k), high := a.high }

/-- With a column more at its end, if there is a sheet for every row of it, one of them at least of those wanted. `next`: the
sheet that goes on from the end of one, of those wanted or of all, and how many times as fast. -/
def Quilt.wider (q : Quilt) (next : Bool → Cell → Option (Cell × Float)) (tol : Float) : Option Quilt := do
  let last : Array Cell := q.cells.map fun (row : Array Cell) => row.back!
  let found : Array (Option (Cell × Float)) := last.map (next true)
  guard (found.any fun (f : Option (Cell × Float)) => f.isSome)
  let column : Array (Cell × Float) ← (last.zip found).mapM fun ((c, f) : Cell × Option (Cell × Float)) => f <|> next false c
  let near := fun (x y : Float) => decide ((x - y).abs < 1e-7 * y)
  let k := (column[0]!).2
  guard (column.all fun (x : Cell × Float) => near x.2 k && (column.filter fun (y : Cell × Float) => y.1.skin = x.1.skin).size = 1)
  -- (Each goes on as the one under it, as the others of its row do.)
  guard ((Array.range (column.size - 1)).all fun (r : Nat) =>
    let up := fun (c : Cell) => c.net.turned ⟨true, false, false⟩
    ((up (column[r]!).1).goesOn (up (column[r + 1]!).1) tol).any fun (x : Float) => near x (q.high[r + 1]! / q.high[r]!))
  return { q with cells := q.cells.mapIdx fun (r : Nat) (row : Array Cell) => row.push (column[r]!).1, wide := q.wide.push (q.wide.back! * k) }

/-- Where a sheet is in the quilts. -/
structure Home where
  quilt : Nat
  row : Nat
  col : Nat
  turn : Turn
deriving Inhabited

/-- Quilts put end to end as long as one runs on into another, and where each sheet is then that had its place in one of them.
`beside`: the sheets that have a side at a place. -/
def joined (l : Array Quilt) (homes : Array (Option Home)) (beside : Pt → Array Nat) (tol : Float) : Array Quilt × Array (Option Home) := Id.run do
  let mut left : Array Bool := Array.replicate l.size true
  let mut out : Array Quilt := #[]; let mut now : Array (Option Home) := Array.replicate homes.size none
  for i in [0:l.size] do
    if !left[i]! then continue
    left := left.set! i false
    let mut q := l[i]!; let mut of : Array Nat := #[i]
    let mut still := 0
    for _ in [0:5 * l.size + 5] do
      if still = 4 then break
      let a := q; let free := left
      let found : Option (Nat × Quilt) := (beside (((a.cells[0]!).back!).net.at_ 1 0.5)).findSome? fun (j : Nat) => do
        let h ← homes[j]!
        guard free[h.quilt]!
        let b ← (l[h.quilt]!).ways.findSome? fun (b : Quilt) => a.onto b tol
        return (h.quilt, b)
      match found with
      | some (k, b) => q := b; of := of.push k; left := left.set! k false; still := 0
      | none => q := q.quarter; still := still + 1
    if q.wide.size * q.high.size < 2 then continue
    for r in [0:q.high.size] do
      for c in [0:q.wide.size] do
        let x := (q.cells[r]!)[c]!; let own := of
        if (homes[x.skin]!).any fun (h : Home) => own.contains h.quilt then now := now.set! x.skin (some ⟨out.size, r, c, x.turn⟩)
    out := out.push q
  return (out, now)

/-- Those of some sheets that are one spline with others of them, put together: each quilt as far as it goes on all along a
side of it, where some of its sheets are not among those by any other sheet there is; and then such as run on into each other
end to end. And where each of those is. -/
def quilts (skins : Array Skin) (wanted : Array Nat) (tol : Float) : Array Quilt × Array (Option Home) := Id.run do
  let mut homes : Array (Option Home) := Array.replicate skins.size none
  -- By the middles of their sides, with the ways out there: most have no other that goes on from them.
  let sides := (wanted.map fun (j : Nat) => Task.spawn fun _ => (Array.range 4).map fun (side : Nat) =>
    let x := borderPar side 0.5; (((skins[j]!).at_ x[0]! x[1]!, ((skins[j]!).normal x[0]! x[1]!).unit) : Pt × Pt)).map Task.get
  let boxes := Boxes.ofPlaces (sides.flatMap fun (l : Array (Pt × Pt)) => l.map (·.1))
  let beside := sides.mapIdx fun (i : Nat) (l : Array (Pt × Pt)) => l.any fun ((p, m) : Pt × Pt) =>
    (boxes.about p tol).any fun (k : Nat) => k / 4 != i && (m.cross ((sides[k / 4]!)[k % 4]!).2).len < 1e-6
  if !beside.any id then return (#[], homes)
  -- What each is as polynomials. (Many may follow a sheet no nearer than could be, by a fold or a tip beside its face: then
  -- it is left as it is.)
  let whole := fun (j : Nat) => (do
    -- (Its neighbours are written in the degree it takes, so that is kept low.)
    let s ← ((skins[j]!).patched 0 1 0 1 tol).toOption
    let off := fun (n : Nat) => (Array.range (2 * n)).map fun (i : Nat) => (i.real + 0.47) / (2 * n.real)
    guard (s.nu * s.nv = 1 || (off s.nu).all fun (u : Float) => (off s.nv).all fun (v : Float) => ((skins[j]!).at_ u v - s.at_ u v).len < 10 * tol)
    return s : Option Splined)
  -- (Found side by side for those; for the rest once it is asked for.)
  let mut nets : Array (Option (Task (Option Splined))) := Array.replicate skins.size none
  for i in [0:wanted.size] do
    let j := wanted[i]!
    if beside[i]! then nets := nets.set! j (some (Task.spawn fun _ => whole j))
  let known := nets
  let net := fun (j : Nat) => match known[j]! with | some t => t.get | none => whole j
  let others := Thunk.mk fun _ =>
    let l := (Array.range skins.size).filter fun (j : Nat) => known[j]!.isNone
    ((l, Boxes.ofPlaces (l.flatMap fun (j : Nat) => (Array.range 4).map fun (side : Nat) => (skins[j]!).border side 0.5)) : Array Nat × Boxes)
  -- The sheet that goes on from the end of one, none of `own`: of those wanted that have no place yet, or of all.
  let next := fun (homes : Array (Option Home)) (own : Array Nat) (fresh : Bool) (a : Cell) =>
    let place := fun (j : Nat) (t : Turn) (u v : Float) => let (x, y) := t.at_ u v; (skins[j]!).at_ x y
    let ends := #[0.5, 0.0, 1].map fun (v : Float) => ((v, place a.skin a.turn 1 v) : Float × Pt)
    let p := (ends[0]!).2
    let there := fun (l : Array Nat) (b : Boxes) => (b.about p tol).map fun (k : Nat) => l[k / 4]!
    let l := there wanted boxes
    let l := if fresh then l.filter fun (j : Nat) => homes[j]!.isNone else l ++ there others.get.1 others.get.2
    (l.filter fun (j : Nat) => !own.contains j).findSome? fun (j : Nat) => Turn.all.findSome? fun (t : Turn) =>
      if ends.all fun ((v, q) : Float × Pt) => (place j t 0 v - q).len < tol then do
        let s ← net j
        let s := s.turned t
        let k ← a.net.goesOn s tol
        return ((⟨j, t, s⟩, k) : Cell × Float)
      else none
  let mine := wanted.foldl (fun (l : Array Bool) (j : Nat) => l.set! j true) (Array.replicate skins.size false)
  let mut out : Array Quilt := #[]
  for i in [0:wanted.size] do
    let j := wanted[i]!
    if !beside[i]! || homes[j]!.isSome then continue
    let some s := net j | continue
    let mut q : Quilt := ⟨#[#[⟨j, default, s.turned default⟩]], #[1], #[1]⟩
    -- On from its end as far as that goes, and then from each other side of it, until it goes on from none.
    let mut still := 0
    for _ in [0:5 * wanted.size + 5] do
      if still = 4 then break
      let own := q.cells.flatMap fun (row : Array Cell) => row.map (·.skin)
      match q.wider (next homes own) tol with
      | some w => q := w; still := 0
      | none => q := q.quarter; still := still + 1
    if q.wide.size * q.high.size < 2 then continue
    for r in [0:q.high.size] do
      for c in [0:q.wide.size] do
        let x := (q.cells[r]!)[c]!
        if homes[x.skin]!.isNone && mine[x.skin]! then homes := homes.set! x.skin (some ⟨out.size, r, c, x.turn⟩)
    out := out.push q
  -- (Each of the rest one of its own.)
  for i in [0:wanted.size] do
    let j := wanted[i]!
    if !beside[i]! || homes[j]!.isSome then continue
    let some s := net j | continue
    homes := homes.set! j (some ⟨out.size, 0, 0, default⟩)
    out := out.push ⟨#[#[⟨j, default, s.turned default⟩]], #[1], #[1]⟩
  return joined out homes (fun (p : Pt) => (boxes.about p tol).map fun (k : Nat) => wanted[k / 4]!) tol

/-- As much of its sheet as a face is on, by the line round it, and a little more for what that has between its places. -/
def Face.reach (f : Face) (skins : Array Skin) (pieces : Array Piece) : (Float × Float) × (Float × Float) :=
  let (u, v) := reachIn pieces skins[f.skin]! (f.loops[0]!)
  ((max 0 (u.1 - 1e-3), min 1 (u.2 + 1e-3)), (max 0 (v.1 - 1e-3), min 1 (v.2 + 1e-3)))

/-- Whether a piece runs, as the one sheet has it, where that ends and the one at the other place goes on, both in one quilt. -/
def Piece.parts (p : Piece) (i j : Nat) (a b : Home) : Bool :=
  let on := fun (i : Nat) (a : Home) (off : Float × Float → Float) => (Array.range p.owners.size).any fun (s : Nat) =>
    p.owners[s]! = i && p.knots.all fun (k : Knot) => (off (a.turn.back k.par[2 * s]! k.par[2 * s + 1]!)).abs < 1e-4
  a.quilt = b.quilt &&
    ((a.row = b.row && a.col + 1 = b.col && on i a (1 - ·.1) && on j b (·.1)) ||
     (a.col = b.col && a.row + 1 = b.row && on i a (1 - ·.2) && on j b (·.2)))

def Piece.straight (p : Piece) (tol : Float) : Bool :=
  let a := p.knots[0]!; let b := p.knots.back!; let w := b.p - a.p
  w.len > tol && (p.knots.all fun x => let t := (x.p - a.p).dot w / w.dot w; -1e-9 ≤ t && t ≤ 1 + 1e-9 && (x.p - a.p.mix b.p t).len < tol) && p.along (fun _ => w) tol

/-- The lines of its sheets an edge runs along, each with where on it the edge begins and ends. -/
def Piece.lines (p : Piece) (skins : Array Skin) (tol : Float) : Array (Path × Float × Float) :=
  let k := p.knots
  (Array.range (2 * p.owners.size)).filterMap fun i =>
    let s := skins[p.owners[i / 2]!]!
    let c := (k[k.size / 2]!).par[i ^^^ 1]!
    let at_ := fun (t : Float) => if i % 2 = 0 then s.at_ t c else s.at_ c t
    if k.all fun x => (at_ x.par[i]! - x.p).len < tol then some (at_, k[0]!.par[i]!, k.back!.par[i]!) else none

/-- An edge as one polynomial, along a line of one of its sheets where that is one. -/
def Piece.plain (p : Piece) (skins : Array Skin) (tol : Float) : Option (Array Pt) :=
  (p.lines skins tol).foldl (init := none) fun best (f, a, b) =>
    match Path.poles (fun m => f (a + (b - a) * m)) tol, best with
    | some l, some m => some (if l.size < m.size then l else m)
    | l, m => l <|> m

/-- The circle an edge runs along, if it does: by the whole of a line of its sheets where it is a part of one, as that of a
short part is told by three places near each other no better than they are known. -/
def Piece.arc (p : Piece) (skins : Array Skin) (tol : Float) : Option (Pt × Pt × Float) :=
  if p.knots.size < 4 then none else
    let lines := (p.lines skins tol).map fun (f, _) => (Array.range 25).map fun i => f (i.real / 24)
    (lines.push (p.knots.map (·.p))).findSome? fun l => do
      let n := l.size - 1
      let (c, z, r) ← circleOf l[0]! l[n / 3]! l[2 * n / 3]! tol
      let long := (Array.range n).foldl (init := 0) fun d i => d + (l[i + 1]! - l[i]!).len
      let tol := enough 3 long (long / r) tol
      let a := p.knots[0]!
      let z := if (z.cross (a.p - c)).dot a.way < 0 then -z else z
      let on := fun (x : Pt) => (Form.ring c z r 0).off x < tol
      guard (l.all on && p.knots.all (on ·.p) && p.along (fun x => z.cross (x - c)) tol)
      return (c, z, r)

/-- Whether a sheet is on a plain surface, by so many places of it. -/
def Skin.lies (s : Skin) (f : Form) (tol : Float) : Bool :=
  (Array.range 49).all fun i => f.off (s.at_ ((i / 7).real / 6) ((i % 7).real / 6)) < tol

/-- What a sheet is written as: a plain surface, if it is within `tol` of one. Where a line of it goes round a circle,
that is about the axis of what it lies on, and how far from that axis the others go tells which that is: straight, a
cylinder or a cone; round, a ring, or a ball about a place on the axis. -/
def Skin.plainly (s : Skin) (tol : Float) : Form :=
  if s.form matches .spline then
    let lines : Array Path := #[fun t => s.at_ t 0.5, fun t => s.at_ 0.5 t]
    let round := lines.flatMap fun f => match circleOf (f 0) (f 0.3) (f 0.7) tol with
      -- (Straight: a cylinder if the others go round a circle, seen along it.)
      | none => lines.filterMap fun g =>
        let z := (f 1 - f 0).unit; let flat := fun (t : Float) => g t - z.smul ((g t).dot z)
        (circleOf (flat 0) (flat 0.3) (flat 0.7) tol).map fun (c, _, r) => Form.cyl c z r
      | some (c, z, _) => lines.flatMap fun g =>
        -- A place of it as how far from the axis and how far along that.
        let turn := fun (t : Float) => let w := g t - c; let h := w.dot z; (⟨(w - z.smul h).len, h, 0⟩ : Pt)
        let a := turn 0; let d := turn 0.7
        -- (One may go on through its tip.)
        #[d.x, -d.x].map (fun x => Form.cone (c + z.smul a.y) z a.x ((x - a.x) / (d.y - a.y))) ++
        match circleOf a (turn 0.3) d tol with
        | none => #[Form.cyl c z a.x]
        | some (m, _, r) => #[Form.ball (c + z.smul m.y) r] ++ #[Form.ring (c + z.smul m.y) z m.x r]
    -- (A cylinder before a cone that is one.)
    let round := round.filter (· matches .cyl ..) ++ round.filter fun f => !(f matches .cyl ..)
    ((#[Form.plane (s.at_ 0.5 0.5) (s.normal 0.5 0.5).unit] ++ round).find? (s.lies · tol)).getD .spline
  else s.form

/-- An edge as polynomials that follow the curve itself, as it is found between its knots. -/
def Piece.chain (p : Piece) (size tol : Float) : Array (Array Pt) :=
  fit (fun a b t =>
    let i := a.toUInt64.toNat; let j := b.toUInt64.toNat
    let k := p.knots[i]!; let l := p.knots[j]!
    if t == 0 then some k.p else if t == 1 then some l.p else
      let x := (p.on k l t).map (·.p)
      -- (Not one of another curve by it.)
      if j = i + 1 then some (x.getD (cubic k l t)) else x.filter fun x => p.off x size < size * 1e-6) tol 0 (p.knots.size - 1).real

/-- A face as written: the faces it is made of, all on one surface, the way it looks against that one's own, and its loops,
each edge with whether it runs its way. -/
structure Whole where
  parts : Array Face
  form : Form
  sense : Bool
  loops : Array (Array (Nat × Bool))
  /-- how it is drawn, if it is, with the lines that draw it -/
  drawn : Option (Drawn × Array Path)
  /-- the spline that its sheets are together, if they are more than one -/
  knitted : Option Knitted
deriving Inhabited

/-- The faces with those that lie on one plain surface side by side made one, and the edges with those that go on along
one line or circle made one: none is left that only parts what the sheets were made in. So are those on sheets that are
one spline together, where that takes no more to write than they do one by one, and turns over nowhere they are: past the
line it would turn at it goes back through itself, and a place there is not one place of it. -/
def Net.whole (n : Net) (tol : Float) : Array Whole × Array Piece × Array (Array (Nat × Bool)) := Id.run do
  -- (Of a spline also how it is drawn, if it is, though it lies on a plain surface.)
  let plains := (n.faces.map fun f => Task.spawn fun _ => Id.run do
    let s := n.skins[f.skin]!; let form := s.plainly tol
    let t := trail n.pieces (f.loops[0]!); let (u, v) := t[t.size / 3]!
    let u := max 1e-3 (min 0.999 u); let v := max 1e-3 (min 0.999 v)
    let form := form.half (s.at_ u v)
    -- (The plain ones' own way out may not be the sheet's.)
    return ((form, match form.normal (s.at_ u v) with
      | some m => (m.dot (s.normal u v) > 0) == f.out
      | none => f.out), if s.form matches .spline then (s.drawn tol).map (·.over n.pieces f) else none)).map Task.get
  -- For each edge the places it has in the loops, and in them all the one after each.
  let mut uses : Array (Nat × Nat × Bool) := #[]
  let mut next := #[]
  for i in [0:n.faces.size] do
    for l in (n.faces[i]!).loops do
      let from_ := uses.size
      for j in [0:l.size] do
        uses := uses.push (i, (l[j]!).piece, (l[j]!).fwd); next := next.push (from_ + (j + 1) % l.size)
  let mut at_ : Array (Array Nat) := Array.replicate n.pieces.size #[]
  for i in [0:uses.size] do at_ := at_.modify (uses[i]!).2.1 (·.push i)
  -- Those that are none of the plain ones nor drawn, as one spline where they are, and the edges between them in it.
  let quiltsOf := fun (free : Nat → Bool) => quilts n.skins (Id.run do
    let mut seen := Array.replicate n.skins.size false; let mut l : Array Nat := #[]
    for i in [0:n.faces.size] do
      let j := (n.faces[i]!).skin
      if free i && !seen[j]! && (n.skins[j]!).jets.wide.isNone then seen := seen.set! j true; l := l.push j
    return l) (tol * 1e-3)
  let jointsOf := fun (homes : Array (Option Home)) => at_.mapIdx fun (p : Nat) (l : Array Nat) => do
    guard (l.size = 2)
    let i := (uses[l[0]!]!).1; let j := (uses[l[1]!]!).1
    let f := n.faces[i]!; let g := n.faces[j]!; let q := n.pieces[p]!
    let a ← homes[f.skin]!; let b ← homes[g.skin]!
    guard ((f.out == a.turn.even) == (g.out == b.turn.even) && (q.parts f.skin g.skin a b || q.parts g.skin f.skin b a))
    return (i, j)
  -- (Which way is out of a face at the middle of an edge of it.)
  let way := fun (p i : Nat) => Id.run do
    let q := n.pieces[p]!; let f := n.faces[i]!; let slot := (q.owners.findIdx? (· = f.skin)).getD 0
    let x := (q.knots[q.knots.size / 2]!).par
    let m := ((n.skins[f.skin]!).normal x[2 * slot]! x[2 * slot + 1]!).unit
    return if f.out then m else -m
  -- (Two drawn one way that meet smooth.)
  let alike := fun (p i j : Nat) (d e : Drawn) =>
    d.turned == e.turned && (d.z.cross e.z).len * n.size < tol && (!d.turned || ((e.o - d.o).cross d.z).len < tol) &&
    (way p i).dot (way p j) > 0 && ((way p i).cross (way p j)).len < 1e-7
  -- A face of a spline that lies on a plain surface is written as the spline, where it goes on smooth into one beside it that is
  -- drawn one way with it or is of one spline with it, and is not on that surface: one face over them all is fewer than one on
  -- each surface they go over. So are those on that surface that go on so into one that is written so.
  let splineOf := fun (i : Nat) => (n.skins[(n.faces[i]!).skin]!).form matches .spline
  let plainAt := fun (i : Nat) => !((plains[i]!).1.1 matches .spline) && splineOf i
  let wide := quiltsOf fun i => splineOf i && (plains[i]!).2.isNone
  let along := (jointsOf wide.2).filterMap id ++ (at_.mapIdx fun (p : Nat) (l : Array Nat) => do
    guard (l.size = 2)
    let i := (uses[l[0]!]!).1; let j := (uses[l[1]!]!).1
    let d ← (plains[i]!).2; let e ← (plains[j]!).2
    guard (alike p i j d e); return (i, j)).filterMap id
  let loose := Id.run do
    let mut loose := Array.replicate n.faces.size false
    for _ in [0:n.faces.size] do
      let mut more := false
      for (i, j) in along do
        for (a, b) in #[(i, j), (j, i)] do
          if plainAt a && !loose[a]! && (loose[b]! || !(n.skins[(n.faces[b]!).skin]!).lies (plains[a]!).1.1 (2 * tol)) then
            loose := loose.set! a true; more := true
      if !more then break
    return loose
  let forms := (Array.range n.faces.size).map fun (i : Nat) => let ((f, o), d) := plains[i]!
    if loose[i]! then (Form.spline, (n.faces[i]!).out, d) else (f, o, if f matches .spline then d else none)
  let free := fun (i : Nat) => let (f, _, d) := forms[i]!; (f matches .spline) && d.isNone
  let (quilts, homes) := if (Array.range n.faces.size).all fun i => free i == (splineOf i && (plains[i]!).2.isNone) then wide
    else quiltsOf free
  let home := fun (i : Nat) => homes[(n.faces[i]!).skin]!
  let joints := jointsOf homes
  let pairs := (at_.map fun l => Task.spawn fun _ => if l.size != 2 then none else
    let i := (uses[l[0]!]!).1; let j := (uses[l[1]!]!).1
    let (f, o, d) := forms[i]!; let (g, o', e) := forms[j]!
    -- (The way out of one is the other's, if they look one way there.)
    let q := n.pieces[(uses[l[0]!]!).2.1]!; let p := (q.knots[q.knots.size / 2]!).p
    let one := match f.normal p, g.normal p with | some a, some b => (a.dot b > 0) == (o == o') | _, _ => false
    if one && (n.skins[(n.faces[j]!).skin]!).lies f (2 * tol) then some (i, j) else
    -- (Or drawn one way, and smooth where they meet.)
    let p := (uses[l[0]!]!).2.1
    if (match d, e with | some d, some e => alike p i j d e | _, _ => false) then some (i, j) else none).filterMap Task.get ++ joints.filterMap id
  let members := fun (group : Array Nat) => (Array.range n.faces.size).groupByKey (group[·]!)
  let row := fun (l : Array Nat) => Drawn.row (l.filterMap fun i => (forms[i]!).2.2) tol
  let group := groups n.faces.size pairs
  -- (Those that make no row stay as they are.)
  let each := members group
  -- What those of each group on one quilt are as one spline: as much of it as they are on, if that turns over nowhere, and by no
  -- more points than they take one by one and the edges between them, each no fewer than the spline has across it.
  let close := tol * 1e-3
  let knits : Array (Option Knitted) := ((Array.range n.faces.size).map fun (i : Nat) => Task.spawn fun _ => (do
    let l := each.getD i #[]
    guard (free i && l.size > 1)
    -- (Two that meet also along an edge within them are not one: that would be gone along twice on it. One that has gone round to where
    -- it began is, with the edge it ends at.)
    guard ((Array.range at_.size).all fun (p : Nat) => joints[p]!.isSome || !(at_[p]!.size = 2 && at_[p]!.all fun (k : Nat) => group[(uses[k]!).1]! == i) ||
      let q := n.pieces[p]!
      (at_[p]!).all fun (k : Nat) => (q.owners.findIdx? (· == (n.faces[(uses[k]!).1]!).skin)).any fun (m : Nat) => #[2 * m, 2 * m + 1].any fun (c : Nat) =>
        q.knots.all fun (x : Knot) => min x.par[c]!.abs (x.par[c]! - 1).abs < 1e-4)
    let own : Array (Home × (Float × Float) × (Float × Float)) ← l.mapM fun (j : Nat) => (home j).map fun (h : Home) =>
      let (u, v) := (n.faces[j]!).reach n.skins n.pieces
      let (a, b) := h.turn.back u.1 v.1; let (c, d) := h.turn.back u.2 v.2
      (h, (min a c, max a c), (min b d, max b d))
    let q := quilts[(own[0]!).1.quilt]!
    let nets := q.cells.map fun (row : Array Cell) => row.map (·.net)
    let span := fun (wide : Array Float) (at_ : Home × (Float × Float) × (Float × Float) → Nat × Float × Float) =>
      own.foldl (init := ((1e300, -1e300) : Float × Float)) fun (lo, hi) (x : Home × (Float × Float) × (Float × Float)) =>
        let (k, a, b) := at_ x; let from_ := (wide.extract 0 k).foldl (· + ·) 0.0
        (min lo (from_ + wide[k]! * a), max hi (from_ + wide[k]! * b))
    let all := laid nets q.wide q.high (span q.wide fun x => (x.1.col, x.2.1)) (span q.high fun x => (x.1.row, x.2.2))
    guard (!all.folds)
    let one := all.knitted close
    let apart := own.foldl (init := 0) fun (m : Nat) ((h, u, v) : Home × (Float × Float) × (Float × Float)) =>
      m + ((laid #[#[(nets[h.row]!)[h.col]!]] #[1] #[1] u v).knitted close).points
    let between := (joints.filter fun (x : Option (Nat × Nat)) => x.any fun ((a, _) : Nat × Nat) => group[a]! == i).size
    guard (one.points ≤ apart + between * (min one.du one.dv + 1))
    return one : Option Knitted)).map Task.get
  let bad := ((Array.range n.faces.size).map fun i => Task.spawn fun _ =>
    group[i]! == i && (if free i then (each.getD i #[]).size > 1 && knits[i]!.isNone
      else (forms[i]!).2.2.isSome && (row (each.getD i #[])).isNone)).map Task.get
  let group := if bad.any id then groups n.faces.size (pairs.filter fun (i, _) => !bad[group[i]!]!) else group
  let each := members group
  let of := fun (i : Nat) => group[(uses[i]!).1]!
  -- (One drawn all round along a way by what is no ellipse has an end where its lines begin: the edge there stays, gone along
  -- both ways. It has no turns for its numbers to go by, and whoever reads it would have to close it himself.)
  let seams := ((Array.range n.faces.size).map fun i => Task.spawn fun _ => (do
    guard (group[i]! = i); let d ← (forms[i]!).2.2; guard !d.turned
    let all := inRow (← row (each.getD i #[]))
    guard ((all 1 - all 0).len < tol && (ovalOf ((Array.range 41).map fun i => all (i.real / 40)) (tol * 1e-3)).isNone)
    return (d, d.flat (all 0)) : Option (Drawn × Pt))).map Task.get
  -- (So does one on a sheet that is a spline, or on some that are one, that this does not go on over: where that has gone round
  -- to where it began.)
  let quilted := (Array.range n.faces.size).map fun (i : Nat) => (home i).isSome && (each.getD i #[]).size > 1
  let inner := at_.mapIdx fun p l => l.size = 2 && of l[0]! = of l[1]! && (!free (of l[0]!) || joints[p]!.isSome) &&
    !(seams[of l[0]!]!).any fun ((d, o) : Drawn × Pt) => (n.pieces[p]!).knots.all fun k => (d.flat k.p - o).len < tol
  -- Round each corner past what is taken out.
  let after := fun (i : Nat) => Id.run do
    let mut j := next[i]!
    for _ in [0:uses.size] do
      let p := (uses[j]!).2.1
      if !inner[p]! then break
      j := next[if (at_[p]!)[0]! = j then (at_[p]!)[1]! else (at_[p]!)[0]!]!
    return j
  let mut loops : Array (Array (Array (Nat × Bool))) := Array.replicate n.faces.size #[]
  let mut seen := uses.map fun (_, p, _) => inner[p]!
  for i in [0:uses.size] do
    if seen[i]! then continue
    let mut l := #[]; let mut j := i
    for _ in [0:uses.size] do
      if seen[j]! then break
      seen := seen.set! j true; l := l.push (uses[j]!).2; j := after j
    loops := loops.modify (of i) (·.push l)
  -- The edges at each corner; where there are but two, on one line or ellipse or smooth, the second goes into the first.
  -- (Smooth in the numbers of the sheets it is on as well: over a fold of one, what is smooth in space turns there. Those of
  -- one spline are one sheet, with its numbers.)
  let sheet := fun (j : Nat) => (homes[j]!).elim j fun (h : Home) => n.skins.size + h.quilt
  let smooth := fun (i j c : Nat) =>
    let way := fun (i j' : Nat) => Id.run do
      let p := n.pieces[i]!
      let some slot := p.owners.findIdx? (sheet · = j') | return none
      let m := p.knots.size - 1
      let (x, y) := if p.first = c then (p.knots[0]!.par, p.knots[1]!.par) else (p.knots[m]!.par, p.knots[m - 1]!.par)
      let (u, v) := (y[2 * slot]! - x[2 * slot]!, y[2 * slot + 1]! - x[2 * slot + 1]!)
      let (u, v) := (homes[p.owners[slot]!]!).elim (u, v) fun (h : Home) =>
        let q := quilts[h.quilt]!; let (a, b) := h.turn.way u v; (a * q.wide[h.col]!, b * q.high[h.row]!)
      let k := 1 / ((u * u + v * v).sqrt + 1e-300)
      return some (u * k, v * k)
    n.pieces[i]!.owners.all fun j' => match way i (sheet j'), way j (sheet j') with
      | some (a, b), some (c, d) => !(n.skins[j']!.form matches .spline) || a * c + b * d < -0.9
      | _, _ => true
  let mut pieces := n.pieces
  let like := held * n.size
  let plain := fun (p : Piece) => p.straight like || (p.arc n.skins like).isSome || (p.oval like).isSome
  -- (A short one is plain whatever it is a part of: it is the next one's if it is no further off that going on over it.)
  let alike := fun (p q : Piece) =>
    let bend := fun (x y : Knot) => (y.way.unit - x.way.unit).smul (1 / (y.p - x.p).len)
    (bend p.knots[p.knots.size - 2]! p.knots.back! - bend q.knots[0]! q.knots[1]!).len * (min p.length q.length) ^ 2 < 8 * like
  let mut parts := (Array.range pieces.size).map fun i => #[(i, false)]
  let mut ends : Array (Array Nat) := Array.replicate n.corners.size #[]
  for i in [0:pieces.size] do
    if !inner[i]! && !(at_[i]!).isEmpty then
      ends := ends.modify (pieces[i]!).first (·.push i) |>.modify (pieces[i]!).last (·.push i)
  let mut gone := Array.replicate pieces.size false
  let mut turned := gone
  let back := fun (p : Piece) => { p with knots := p.knots.reverse.map fun k => { k with way := -k.way }, first := p.last, last := p.first }
  for c in [0:ends.size] do
    let #[i, j] := ends[c]! | continue
    if i = j || (at_[i]!).size != 2 || (at_[j]!).size != 2 then continue
    let flip := (pieces[i]!).last != c; let flip' := (pieces[j]!).first != c
    let p := if flip then back pieces[i]! else pieces[i]!
    let q := if flip' then back pieces[j]! else pieces[j]!
    let a := (p.knots.back!).way; let b := (q.knots[0]!).way
    -- (Which of those gone into one is the one that ends there.)
    let endOf := fun (i : Nat) => (parts[i]!.find? fun (k, _) => n.pieces[k]!.first = c || n.pieces[k]!.last = c).elim i (·.1)
    let one : Piece := { owners := #[], knots := p.knots.pop ++ q.knots, first := p.first, last := q.last }
    if !smooth (endOf i) (endOf j) c || !(plain one || (a.dot b > 0 && (a.cross b).len < 1e-7 && (alike p q || !plain p && !plain q))) then continue
    let turn := fun (flip : Bool) (l : Array (Nat × Bool)) => if flip then l.reverse.map fun (k, f) => (k, !f) else l
    parts := parts.set! i (turn flip parts[i]! ++ turn flip' parts[j]!)
    pieces := pieces.set! i one; gone := gone.set! j true
    if flip then turned := turned.modify i (!·)
    ends := ends.modify q.last (·.map fun k => if k = j then i else k)
  let wholes := ((Array.range n.faces.size).map fun i => Task.spawn fun _ => if group[i]! != i then none else
    let l := each.getD i #[]; let (form, sense, drawn) := forms[i]!
    -- (They look as their spline does if its numbers go round as the sheet's do.)
    let sense := if quilted[i]! then sense == ((home i).map (·.turn.even)).getD true else sense
    some (⟨l.map (n.faces[·]!), form, sense,
      (loops[i]!).map fun l => l.filterMap fun (p, fwd) => if gone[p]! then none else some (p, fwd != turned[p]!),
      drawn.bind fun d => (row l).map fun r => (d, r), if quilted[i]! then knits[i]! else none⟩ : Whole)).filterMap Task.get
  return (wholes, pieces, parts)

def Net.body (n : Net) : W (List Nat) := do
  let tol := n.size * 1e-8
  let (wholes, pieces, parts) := n.whole tol
  -- (A line, a circle or an ellipse only as near as sheets are held: what is further off is another curve.)
  let before := n.pieces; let close := tol * 1e-3; let like := held * n.size
  let n := { n with pieces }
  let used := wholes.flatMap fun f => f.loops.flatten.map (·.1)
  let mut marks := Array.replicate n.pieces.size false
  let mut tips := Array.replicate n.corners.size false
  -- What each edge runs along: none of the plain ones is followed by polynomials.
  for i in used do marks := marks.set! i true; tips := tips.set! (n.pieces[i]!).first true |>.set! (n.pieces[i]!).last true
  let mut vertices := #[]
  for i in [0:n.corners.size] do
    vertices := vertices.push (← if tips[i]! then do put ("VERTEX_POINT(''," ++ ref (← point n.corners[i]!) ++ ")") else pure 0)
  let drawn := marks
  let lines := (n.pieces.mapIdx fun i p => Task.spawn fun _ =>
    let straight := drawn[i]! && p.straight like
    let arc := if !drawn[i]! || straight then none else p.arc n.skins like
    let oval := if !drawn[i]! || straight || arc.isSome then none else p.oval like
    let polys := if !drawn[i]! || straight || arc.isSome || oval.isSome then #[] else
      parts[i]!.flatMap fun (k, flip) =>
        let q := before[k]!
        let l := match q.plain n.skins close with | some l => #[l] | none => q.chain n.size close
        if flip then (l.map (·.reverse)).reverse else l
    (straight, arc, oval, polys)).map Task.get
  let mut edges := Array.replicate n.pieces.size 0
  for i in [0:n.pieces.size] do
    if marks[i]! then
      let p := n.pieces[i]!
      let k := p.knots
      let k := k.modify 0 fun x => { x with p := n.corners[p.first]! }
      let k := k.modify (k.size - 1) fun x => { x with p := n.corners[p.last]! }
      let (straight, arc, oval, polys) := lines[i]!
      let c ← if straight then do
          let d ← put ("DIRECTION(''," ++ triple (k.back!.p - k[0]!.p).unit ++ ")")
          put ("LINE(''," ++ ref (← point k[0]!.p) ++ "," ++ ref (← put ("VECTOR(''," ++ ref d ++ ",1.)")) ++ ")")
        else match arc, oval with
        | some (c, z, r), _ => put ("CIRCLE(''," ++ ref (← frame c z (k[0]!.p - c).unit) ++ "," ++ dec r ++ ")")
        | none, some (e, z) => put ("ELLIPSE(''," ++ ref (← frame e.o z e.a.unit) ++ "," ++ dec e.a.len ++ "," ++ dec e.b.len ++ ")")
        -- (To the very corners.)
        | none, none => putChain (polys.modify 0 (·.set! 0 k[0]!.p) |>.modify (polys.size - 1) fun l => l.set! (l.size - 1) k.back!.p) close
      edges := edges.set! i (← put ("EDGE_CURVE(''," ++ ref vertices[p.first]! ++ "," ++ ref vertices[p.last]! ++ "," ++ ref c ++ ",.T.)"))
  -- Where a loop begins. Whoever reads it finds the middle of its first edge on the sheet, follows that to both its ends, and
  -- then each edge from where the last one ended. So where the sheet comes back to a place just past the line it turns over at,
  -- and one edge ends there at other numbers than the next sets out from, there it begins, and is gone into from neither. And
  -- else where the rates of the sheet are the least square to each other, as the way a curve sets out is not told there, for how
  -- square they are at the middle of the edge after it, which has to be found.
  let begun := fun (f : Whole) (l : Array (Nat × Bool)) => Id.run do
    let uses : Array Use := f.parts.flatMap fun (g : Face) => g.loops.flatten
    -- The sheet and its numbers where an edge sets out, half way on it, and where it ends.
    let on := l.map fun ((e, fwd) : Nat × Bool) =>
      let own := if fwd then parts[e]! else (parts[e]!).reverse
      let at_ := fun ((k, flip) : Nat × Bool) (half : Nat) =>
        let q := before[k]!; let fwd := fwd != flip; let m := q.knots.size - 1
        let (j, slot) := ((uses.find? fun (x : Use) => x.piece = k && x.fwd == fwd).map fun (x : Use) => (x.skin, x.slot)).getD (q.owners[0]!, 0)
        -- (Half way: between the two knots next to it.)
        let x := fun (i : Nat) => (q.knots[if fwd then i else m - i]!).par
        if half = 1 then
          let a := x (m / 2); let b := x ((m + 1) / 2)
          ((j, (a[2 * slot]! + b[2 * slot]!) / 2, (a[2 * slot + 1]! + b[2 * slot + 1]!) / 2) : Nat × Float × Float)
        else
          -- (Come to from the knot next to it, along the edge: a corner may have the numbers of but one of its edges.)
          let end_ := fun (i : Nat) => q.knots[if fwd == (half == 0) then i else m - i]!
          let a := end_ 1; let b := end_ 0; let s := n.skins[j]!
          let (u, v) := (#[0.5, 0.75, 0.9, 0.97] : Array Float).foldl (init := (a.par[2 * slot]!, a.par[2 * slot + 1]!)) fun ((u, v) : Float × Float) (t : Float) =>
            match q.on a b t with | some (m : Knot) => s.foot m.p u v | none => (u, v)
          let (u, v) := s.foot b.p u v
          (j, u, v)
      ((at_ own[0]! 0, at_ own[own.size / 2]! 1, at_ own.back! 2) : (Nat × Float × Float) × (Nat × Float × Float) × (Nat × Float × Float))
    let apart : Array Float := (Array.range l.size).map fun (i : Nat) =>
      let (j, u, v) := (on[(i + l.size - 1) % l.size]!).2.2; let (j', u', v') := (on[i]!).1
      if j == j' then max (u - u').abs (v - v').abs else 0.0
    let far := (List.range l.size).foldl (init := 0) fun (m i : Nat) => if apart[i]! > apart[m]! then i else m
    if f.drawn.isNone && apart[far]! > 1e-4 then return far
    let square := fun ((j, u, v) : Nat × Float × Float) => let (a, b) := (n.skins[j]!).rates u v; (a.cross b).len / (a.len * b.len + 1e-300)
    let least : Array Float := on.map fun ((a, m, _) : (Nat × Float × Float) × (Nat × Float × Float) × (Nat × Float × Float)) => square a / (square m + 1e-300)
    return (List.range l.size).foldl (init := 0) fun (m i : Nat) => if least[i]! < 0.9 * least[m]! then i else m
  -- Faces, and those that share an edge together.
  let mut made : Array (Nat × (Pt → Float) × Array Nat) := #[]
  -- (The sheets to be written by points, those found side by side.)
  let sheets : Array (Task (Except String Knitted)) := wholes.map fun f => Task.spawn fun _ =>
    if f.drawn.isSome || f.knitted.isSome || !(f.form matches .spline) then throw "" else
      let a := f.parts[0]!; let s := n.skins[a.skin]!
      let sheet := match s.jets.wide with
        | some f => (⟨f, .spline⟩ : Skin).patched 0 1 0 1 close
        | none => let (u, v) := a.reach n.skins before; s.patched u.1 u.2 v.1 v.2 close
      sheet.map (·.alone close)
  for (f, sheet) in wholes.zip sheets do
    let a := f.parts[0]!; let s := n.skins[a.skin]!
    let mut bounds : List Nat := []
    for l in f.loops do
      let first := if s.form matches .spline && s.jets.wide.isNone then begun f l else 0
      let l := l.extract first l.size ++ l.extract 0 first
      let o ← Step.loop (l.toList.map fun (e, fwd) => (edges[e]!, fwd))
      bounds := bounds ++ [← put ((if f.loops.size = 1 then "FACE_OUTER_BOUND(''," else "FACE_BOUND(''," ) ++ ref o ++ ",.T.)")]
    -- (All of a ball or a ring, which has no edge.)
    if bounds.isEmpty then
      let v ← put ("VERTEX_POINT(''," ++ ref (← point (s.at_ 0 0)) ++ ")")
      bounds := [← put ("FACE_BOUND(''," ++ ref (← put ("VERTEX_LOOP(''," ++ ref v ++ ")")) ++ ",.T.)")]
    let surface ← if let some (d, l) := f.drawn then do
        -- (An ellipse all round its own way, but about an axis only if clear of it: it would pass each place twice else.)
        let c ← writeLine l close fun e => !d.turned || (d.flat e.o).x > e.a.len + tol
        let z ← put ("DIRECTION(''," ++ triple d.z ++ ")")
        if d.turned then put ("SURFACE_OF_REVOLUTION(''," ++ ref c ++ "," ++ ref (← put ("AXIS1_PLACEMENT(''," ++ ref (← point d.o) ++ "," ++ ref z ++ ")")) ++ ")")
        else put ("SURFACE_OF_LINEAR_EXTRUSION(''," ++ ref c ++ "," ++ ref (← put ("VECTOR(''," ++ ref z ++ ",1.)")) ++ ")")
      else match f.form with
      | .spline => (match f.knitted with
        | some k => k.put
        | none => do (← sheet.get).put)
      | .plane o z => put ("PLANE(''," ++ ref (← frame o z) ++ ")")
      | .cyl o z r => put ("CYLINDRICAL_SURFACE(''," ++ ref (← frame o z) ++ "," ++ dec r ++ ")")
      | .cone o z r k =>
        let (o, z, k) := if k < 0 then (o, -z, -k) else (o, z, k)
        put ("CONICAL_SURFACE(''," ++ ref (← frame o z) ++ "," ++ dec r ++ "," ++ dec k.atan ++ ")")
      | .ball o r =>
        let (z, x) := poles o (f.loops.flatten.flatMap fun (e, _) => (n.pieces[e]!).knots.map (·.p))
        let way := fun ((x, y, z) : Int × Int × Int) => (⟨Float.ofInt x, Float.ofInt y, Float.ofInt z⟩ : Pt).unit
        put ("SPHERICAL_SURFACE(''," ++ ref (← frame o (way z) (way x)) ++ "," ++ dec r ++ ")")
      | .ring o z R r =>
        let sizes := ref (← frame o z) ++ "," ++ dec R.abs ++ "," ++ dec r
        -- (One that goes through itself on its axis is its outer part, or its inner one with its middle past the axis.)
        if R > r then put ("TOROIDAL_SURFACE(''," ++ sizes ++ ")")
        else put ("DEGENERATE_TOROIDAL_SURFACE(''," ++ sizes ++ "," ++ (if R < 0 then ".F." else ".T.") ++ ")")
    let e ← put ("ADVANCED_FACE(''," ++ refs bounds ++ "," ++ ref surface ++ "," ++ tf (match f.drawn with | some (d, _) => d.like == f.sense | none => f.sense) ++ ")")
    let old := { n with pieces := before }
    made := made.push (e, fun c => f.parts.foldl (fun v g => v + old.third g c) 0, f.loops.flatten.map (·.1))
  -- Those that share an edge together.
  let mut first := Array.replicate n.pieces.size made.size
  let mut pairs := #[]
  for i in [0:made.size] do
    for p in (made[i]!).2.2 do
      if first[p]! < made.size then pairs := pairs.push (first[p]!, i) else first := first.set! p i
  let group := groups made.size pairs
  let each := (Array.range made.size).groupByKey (group[·]!)
  let mut solids : Array (Nat × Float) := #[]
  let mut hollows : Array (Nat × Float) := #[]
  for g in [0:made.size] do
    let own := each.getD g #[]
    if own.isEmpty then continue
    -- (About a place on it: from far off what is thin would be lost.)
    let a := (wholes[own[0]!]!).parts[0]!
    let c := (n.skins[a.skin]!).at_ 0.5 0.5
    let v := (own.map fun i => Task.spawn fun _ => (made[i]!).2.1 c).foldl (fun s t => s + t.get) 0
    let sh ← put ("CLOSED_SHELL(''," ++ refs (own.toList.map fun i => (made[i]!).1) ++ ")")
    if v > 0 then solids := solids.push (sh, v) else hollows := hollows.push (sh, v)
  if solids.isEmpty then throw "a shell inside out"
  if hollows.size > 0 && solids.size > 1 then throw "hollows among more solids than one"
  if hollows.isEmpty then solids.toList.mapM fun (s, _) => put ("MANIFOLD_SOLID_BREP(''," ++ ref s ++ ")")
  else
    let l ← hollows.mapM fun (h, _) => put ("ORIENTED_CLOSED_SHELL('',*," ++ ref h ++ ",.T.)")
    return [← put ("BREP_WITH_VOIDS(''," ++ ref (solids[0]!).1 ++ "," ++ refs l.toList ++ ")")]

def Shape.step (s : Shape) (name : String) : Except String String := do
  Step.wrap name (← s.net).body

/-! ### Plain solids -/

/-- A frame: where from, and its three ways. -/
structure Frame where
  o : Pt := ⟨0, 0, 0⟩
  x : Pt := ⟨1, 0, 0⟩
  y : Pt := ⟨0, 1, 0⟩
  z : Pt := ⟨0, 0, 1⟩
deriving Inhabited
namespace Frame
@[inline] def at_ (f : Frame) (a b c : Float) : Pt := f.o + f.x.smul a + f.y.smul b + f.z.smul c
@[inline] def put (f : Frame) (p : Pt) : Pt := f.at_ p.x p.y p.z
def way (f : Frame) (p : Pt) : Pt := f.x.smul p.x + f.y.smul p.y + f.z.smul p.z
@[inline] def back (f : Frame) (p : Pt) : Pt := let d := p - f.o; ⟨d.dot f.x, d.dot f.y, d.dot f.z⟩
def unway (f : Frame) (d : Pt) : Pt := ⟨d.dot f.x, d.dot f.y, d.dot f.z⟩
/-- About an axis from `o` along `z`. (Its first way is none in particular, as what begins there
would lie on some plane of symmetry else.) -/
def along (o z : Pt) : Frame :=
  let z := z.unit; let a := z.across; let b := z.cross a
  let x := a.smul 0.7390851 + b.smul (1 - 0.7390851 * 0.7390851).sqrt
  ⟨o, x, z.cross x, z⟩
end Frame

/-- A flat sheet about `o`, of half sides `u` and `w`. -/
def flat (o u w : Pt) : Skin := ⟨fun s t => o + u.smul (2 * s - 1) + w.smul (2 * t - 1), .plane o (u.cross w).unit⟩

def halfSpace (o out : Pt) (reach : Float) : Shape :=
  let n := out.unit; let x := n.across; let y := n.cross x
  ⟨#[flat o (x.smul reach) (y.smul reach)], fun p => (p - o).dot n, false⟩

/-- A box in a frame. -/
def boxIn (f : Frame) (lo hi : Pt) : Shape :=
  let m := (lo + hi).smul 0.5; let h := (hi - lo).smul 0.5
  let face := fun (a b c : Pt) (ha hb hc s : Float) => flat (f.put m + a.smul (s * ha)) (b.smul hb) (c.smul hc)
  ⟨#[face f.x f.y f.z h.x h.y h.z 1, face f.x f.y f.z h.x h.y h.z (-1), face f.y f.z f.x h.y h.z h.x 1,
     face f.y f.z f.x h.y h.z h.x (-1), face f.z f.x f.y h.z h.x h.y 1, face f.z f.x f.y h.z h.x h.y (-1)],
   fun p => let d := f.back p - m; max (d.x.abs - h.x) (max (d.y.abs - h.y) (d.z.abs - h.z)), false⟩

def box (lo hi : Pt) : Shape := boxIn {} lo hi

/-- What a row of points in the half plane `(r, z)` turns into: straight between them, or round a
middle. Each step is a sheet to each half turn. -/
inductive Turned where
  | line (a b : Float × Float)
  /-- round `c`, from one angle to another -/
  | arc (c : Float × Float) (r t0 t1 : Float)
deriving Inhabited

/-- What it turns into from one angle to another. -/
def Turned.over (f : Frame) (a b : Float) (g : Turned) : Skin :=
  let spin := fun (r z u : Float) => let t := a + (b - a) * u; f.at_ (r * t.cos) (r * t.sin) z
  match g with
  | .line (r0, z0) (r1, z1) =>
    let form : Form := if z0 == z1 then .plane (f.at_ 0 0 z0) f.z
      else if r0 == r1 then .cyl f.o f.z r0 else .cone (f.at_ 0 0 z0) f.z r0 ((r1 - r0) / (z1 - z0))
    ⟨fun u v => spin (r0 + (r1 - r0) * v) (z0 + (z1 - z0) * v) u, form⟩
  | .arc (c, d) r t0 t1 =>
    let form : Form := if c == 0 then .ball (f.at_ 0 0 d) r else .ring (f.at_ 0 0 d) f.z c r
    ⟨fun u v => let t := t0 + (t1 - t0) * v; spin (c + r * t.cos) (d + r * t.sin) u, form⟩
def Turned.skins (f : Frame) (g : Turned) : Array Skin := #[g.over f 0 pi, g.over f pi (2 * pi)]

/-- A cylinder about an axis from one end to the other. -/
def rod (a b : Pt) (r : Float) : Shape :=
  let f := Frame.along a (b - a); let h := (b - a).len
  ⟨#[Turned.line (0, 0) (r, 0), .line (r, 0) (r, h), .line (r, h) (0, h)].flatMap (·.skins f),
   fun p => let q := f.back p; max ((q.x * q.x + q.y * q.y).sqrt - r) (max (-q.z) (q.z - h)), false⟩

def ball (o : Pt) (r : Float) : Shape :=
  ⟨(Turned.arc (0, 0) r (-pi / 2) (pi / 2)).skins { o }, fun p => (p - o).len - r, false⟩


/-! ### Curves and sheets of them -/

def line (a b : Pt) : Path := fun t => a.mix b t

/-- The curve of Bézier's with these points. -/
def bez (l : Array Pt) : Path := fun t => Id.run do
  let mut l := l
  for _ in [1:l.size] do
    l := (Array.range (l.size - 1)).map fun i => (l[i]!).mix l[i + 1]! t
  return l[0]!

/-- The spline of degree `d` on its knots, by the span `k` holds (so that it is one polynomial on
each part between two knots, and beyond). -/
def spline (d : Nat) (knots : Array Float) (l : Array Pt) (k : Nat) : Path := fun t => polar d knots l k (Array.replicate d t)

/-- The points of Bézier's of a span of a spline: each is the spline's own at so many of the one end
and the rest of the other. -/
def spanPoints (d : Nat) (knots : Array Float) (l : Array Pt) (k : Nat) : Array Pt :=
  -- (The end's numbers first.)
  (Array.range (d + 1)).map fun (m : Nat) => polar d knots l k (ofTwo d (d - m) knots[k + 1]! knots[k]!)

/-- A span over 0 to 1, as the numbers by each power: the differences of those, times how many ways. -/
def spanPowers (d : Nat) (knots : Array Float) (l : Array Pt) (k : Nat) : FloatArray := Id.run do
  let mut c := spanPoints d knots l k
  let mut out : Array Pt := #[]
  let mut ways := 1.0
  for m in [0:d + 1] do
    out := out.push ((c[0]!).smul ways)
    c := (Array.range (c.size - 1)).map fun i => c[i + 1]! - c[i]!
    ways := ways * (d - m).real / (m + 1).real
  return floats out

/-- A net of Bézier's points row after row, each times how many ways it comes. -/
def waysNet (c : Array (Array Pt)) : FloatArray := Id.run do
  let d := c.size - 1; let e := c[0]!.size - 1
  let mut out := FloatArray.empty
  let mut a := 1.0
  for i in [0:d + 1] do
    let mut b := a
    for j in [0:e + 1] do
      let p := (c[i]!)[j]!
      out := ((out.push (b * p.x)).push (b * p.y)).push (b * p.z)
      b := b * (e - j).real / (j + 1).real
    a := a * (d - i).real / (i + 1).real
  return out

/-- What is left of its sum at two numbers: so many rows and so many points of this one, the next at `k`; what the rows before
come to, and this one so far. (Each as `(… (p₀ t' + p₁ t) t' + p₂ t²) …`, `t'` what is left of `t` to 1. All in floats as
they are: this is where most of the time goes.) -/
def waysSum (c : FloatArray) (e : Nat) (u u' v v' : Float) (i j k : Nat) (sx sy sz s x y z w : Float) : Pt :=
  match i, j with
  | i, j + 1 =>
    let w := w * v
    waysSum c e u u' v v' i j (k + 3) sx sy sz s (x * v' + w * c.get! k) (y * v' + w * c.get! (k + 1)) (z * v' + w * c.get! (k + 2)) w
  | 0, 0 => ⟨sx * u' + s * x, sy * u' + s * y, sz * u' + s * z⟩
  | i + 1, 0 =>
    waysSum c e u u' v v' i e (k + 3) (sx * u' + s * x) (sy * u' + s * y) (sz * u' + s * z) (s * u) (c.get! k) (c.get! (k + 1)) (c.get! (k + 2)) 1
termination_by (i, j)

/-- The sheet with these points of Bézier's. -/
def bezier (c : Array (Array Pt)) : Skin :=
  let l := waysNet c
  ⟨at_ l (c.size - 1) (c[0]!.size - 1), .spline⟩
where at_ (c : FloatArray) (d e : Nat) (u v : Float) : Pt :=
  waysSum c e u (1 - u) v (1 - v) d e 3 0 0 0 1 (c.get! 0) (c.get! 1) (c.get! 2) 1

def powersFrom (c : FloatArray) (t x y z : Float) : Nat → Pt
  | 0 => ⟨x, y, z⟩
  | i + 1 => powersFrom c t (x * t + c.get! (3 * i)) (y * t + c.get! (3 * i + 1)) (z * t + c.get! (3 * i + 2)) i
def powers (c : FloatArray) (t : Float) : Pt := powersFrom c t 0 0 0 (c.size / 3)


/-- The spans of a spline that are not empty, each from 0 to 1. -/
def spans (d : Nat) (knots : Array Float) (l : Array Pt) : Array Path :=
  let all := ((Array.range l.size).filter fun k => k ≥ d && knots[k + 1]! > knots[k]!).map (spanPowers d knots l)
  all.map powers

/-- A closed even spline through its points round. -/
def closedSpans (d : Nat) (l : Array Pt) : Array Path :=
  let n := l.size
  let m := l ++ l.extract 0 d
  let m := if m.size < n + d then m ++ l.extract 0 (n + d - m.size) else m
  let knots := (Array.range (n + 2 * d + 1)).map fun i => i.real
  let all := (Array.range n).map fun i => spanPowers d knots m (i + d)
  all.map powers

/-- How a curve goes at a number. -/
def Path.rate (f : Path) (t : Float) : Pt :=
  let h := 1e-3
  ((f (t + h) - f (t - h)).smul 8 - (f (t + 2 * h) - f (t - 2 * h))).smul (1 / (12 * h))
/-- The way to the right of a curve, looking against `z`: out, from one that goes round it. -/
def Path.out (f : Path) (z : Pt := ⟨0, 0, 1⟩) : Path := fun t => ((f.rate t).cross z).unit
/-- The curve that far to the right of it. -/
def Path.beside (f : Path) (d : Float) (z : Pt := ⟨0, 0, 1⟩) : Path := fun t => f t + (f.out z t).smul d

/-- The straight lines between two curves, at the same numbers of each. -/
def ruled (a b : Path) (form : Form := .spline) : Skin := ⟨fun u v => (a u).mix (b u) v, form⟩

/-- A flat face a closed row of curves bounds, all of which is seen from `c`, as a part to each. -/
def lid (c : Pt) (l : Array Path) : Array Skin :=
  let n := Id.run do
    let mut n : Pt := ⟨0, 0, 0⟩
    for f in l do for i in [0:8] do
      n := n + (f (i.real / 8) - c).cross (f ((i + 1).real / 8) - c)
    return n.unit
  l.map fun f => ruled (fun _ => c) f (.plane c n)

/-- A section carried along a path: `f` the place for each part of it, the next going on from the
last, and the section of curves in the numbers of that place. Flat ends. -/
def carried (f : Array (Float → Frame)) (sec : Array Path) (middle : Pt := ⟨0, 0, 0⟩) : Shape :=
  let walls := f.flatMap fun f => sec.map fun g => (⟨fun u v => (f v).put (g u), .spline⟩ : Skin)
  let end_ := fun (p : Frame) => lid (p.put middle) (sec.map fun g u => p.put (g u))
  ⟨walls ++ end_ (f[0]! 0) ++ end_ (f.back! 1), fun _ => 1, true⟩

/-- The curves of a polygon, and of a circle in as many parts. -/
def sides (l : Array Pt) : Array Path := l.mapIdx fun i p => line p l[(i + 1) % l.size]!
def round (r : Float) (n : Nat := 2) (c : Pt := ⟨0, 0, 0⟩) : Array Path :=
  (Array.range n).map fun i t => let a := 2 * pi * (i.real + t) / n.real; c + ⟨r * a.cos, r * a.sin, 0⟩

/-- What is under a sheet over a rectangle, in parts: the sheet's own cuts each way, and the floor. -/
def under (top : Array (Array Skin)) (z : Float) : Array Skin := Id.run do
  let down := fun (p : Pt) => (⟨p.x, p.y, z⟩ : Pt)
  let nu := top.size
  let mut out := #[]
  for i in [0:nu] do
    let row := top[i]!
    for j in [0:row.size] do
      let s := row[j]!
      let o := s.at_ 0.5 0.5
      out := out.push s |>.push ⟨fun u v => down (s.at_ u v), .plane (down o) ⟨0, 0, 1⟩⟩
      let wall := fun (f : Path) =>
        let a := f 0; let d := f 1 - a
        ruled (fun t => down (f t)) f (.plane (down a) (Pt.unit ⟨d.y, -d.x, 0⟩))
      if i = 0 then out := out.push (wall (s.at_ 0 ·))
      if i + 1 = nu then out := out.push (wall (s.at_ 1 ·))
      if j = 0 then out := out.push (wall (s.at_ · 0))
      if j + 1 = row.size then out := out.push (wall (s.at_ · 1))
  return out

/-- The sheets of a spline of two numbers, a row of them to each span of the first. -/
def splineNet (d e : Nat) (us vs : Array Float) (net : Array (Array Pt)) : Array (Array Skin) :=
  let spans := fun (d : Nat) (k : Array Float) (n : Nat) => (Array.range n).filter fun i => i ≥ d && k[i + 1]! > k[i]!
  let rows := (Array.range net[0]!.size).map fun j => net.map fun row => row[j]!
  let all := (spans d us net.size).map fun i =>
    let l := rows.map fun col => spanPoints d us col i
    (spans e vs net[0]!.size).map fun j => (Array.range (d + 1)).map fun m => spanPoints e vs (l.map fun c => c[m]!) j
  all.map fun row => row.map bezier

def clamped (d : Nat) : Array Float := Array.replicate (d + 1) 0 ++ Array.replicate (d + 1) 1
end LeanKernel.Net
