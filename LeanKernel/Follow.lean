/-
What a body passes through along a path of pieces, as a mill's program gives them.

Each piece is a motion the body sees as the same all the time, and draws sheets of its own; and the body stands where
one begins and ends. Most of those sheets bound nothing: where one piece goes on smoothly from another what stands between
them is within what both draw, which is told from how the body goes there; and a path that comes back over itself draws the
same walls again, which lie on those. Of the others only those are kept that have a face somewhere, looked for in squares
as fine as a part of the body, by the pieces that come near each; and of those that lie on one surface only as many as cover
it. One that shares its surface with none is kept no wider than where it can have a face. What is narrower than an eighth of
such a square may be missed, but not what shows of the body where the path bends a little, nor what comes over a border from
the next that a piece draws: those are looked for where they are.
-/
import LeanKernel.Carry
namespace LeanKernel.Net
open scoped FloatConst

/-- A piece of a path: straight on to a place, or round an axis by an angle, right-handed. -/
inductive Go where
  | to (p : Pt)
  | round (o z : Pt) (a : Float)

/-- The motions of a path, each from where the last one stopped, of a body that is drawn at the origin and stands at
`start` first. Round an axis the body turns with the path: for one that is round about that way itself, the same as if it
kept its direction. -/
def course (start : Pt) (l : Array Go) : Array Motion := Id.run do
  let mut f : Frame := { o := start }
  let mut out := #[]
  for g in l do
    let from_ := f
    let m : Motion := match g with
      | .to p =>
        let d := p - from_.o
        ⟨fun t q => from_.put q + d.smul t, fun t q => from_.back (q - d.smul t)⟩
      | .round o z a =>
        let z := z.unit
        ⟨fun t q => Motion.turn o z (a * t) (from_.put q), fun t q => from_.back (Motion.turn o z (-(a * t)) q)⟩
    let o := m.move 1 ⟨0, 0, 0⟩
    f := ⟨o, m.move 1 ⟨1, 0, 0⟩ - o, m.move 1 ⟨0, 1, 0⟩ - o, m.move 1 ⟨0, 0, 1⟩ - o⟩
    out := out.push m
  return out

/-- A path whose pieces that go straight on from one another, as places read off a surface often have them, are one piece: told
by where some places of the body go. -/
def straightened (path : Array Motion) (spots : Array Pt) (tol : Float) : Array Motion :=
  -- How far the body slides, if that is all it does.
  let slid := fun (m : Motion) =>
    let d := m.move 1 spots[0]! - m.move 0 spots[0]!
    if spots.all fun (p : Pt) => (m.move 1 p - m.move 0 p - d).len < tol && (m.move 0.41 p - m.move 0 p - d.smul 0.41).len < tol
      then some d else none
  -- (Each with the piece it begins with.)
  let l := path.foldl (init := (#[] : Array (Motion × Motion × Option Pt))) fun out m => match out.back?, slid m with
    | some (_, first, some a), some b =>
      let d := a + b
      if a.dot b > 0 && (a.cross d).len < tol * d.len && spots.all fun (p : Pt) => (first.move 0 p + a - m.move 0 p).len < tol then
        out.pop.push (⟨fun t p => first.move 0 p + d.smul t, fun t q => first.back 0 (q - d.smul t)⟩, first, some d)
      else out.push (m, m, some b)
    | _, d => out.push (m, m, d)
  l.map fun x => x.1

/-- The box of rows of places, each along a curve, with what the curves bulge between them. -/
def boxed (rows : Array (Array Pt)) : Pt × Pt :=
  let big : Pt := ⟨1e300, 1e300, 1e300⟩; let none_ : Pt := ⟨0, 0, 0⟩
  let (lo, hi, g) := rows.foldl (init := (big, -big, none_)) fun m l =>
    (Array.range l.size).foldl (init := m) fun (lo, hi, g) i =>
      let p := l[i]!
      let d := if i < 2 then none_ else p + l[i - 2]! - (l[i - 1]!).smul 2
      (lower lo p, upper hi p, upper g (upper d (-d)))
  (lo - g, hi + g)

/-- Places of a sheet in rows both ways. -/
def Skin.rows (s : Skin) : Array (Array Pt) :=
  let l := (Array.range 17).map fun i => i.real / 16
  l.flatMap fun a => #[l.map fun b => s.at_ a b, l.map fun b => s.at_ b a]

/-- How far a place is out of a box. -/
def outOf (box : Pt × Pt) (p : Pt) : Float := (p - upper box.1 (lower box.2 p)).len

instance : Inhabited Motion := ⟨⟨fun _ p => p, fun _ p => p⟩⟩

/-- The least a body's side comes to at a place, and `r` more, along a motion the body sees as the same all the time; or
some value below zero there. It changes no faster than the place goes as the body sees it, so from far above zero much is
passed over; near it, it is looked at in steps of `step`. If `keen` the least between those is found too. -/
def Motion.lowest (m : Motion) (side : Pt → Float) (p : Pt) (r step : Float) (keen : Bool) : Float := Id.run do
  let f := fun (t : Float) => side (m.back t p) + r
  let rate := 501 * (m.back 0.501 p - m.back 0.499 p).len + 1e-300
  let h := min 0.25 (step / rate)
  let tiny := 1e-11 * step
  let mut a := 0.0; let mut b := 0.0          -- the last two places
  let mut fa := 1e300; let mut fb := f 0
  if fb < 0 then return fb
  let mut best := fb
  for _ in [0:(1 / h).ceil.toUInt64.toNat + 3] do
    let last := b ≥ 1
    let c := if last then 1 else min 1 (b + max (fb / rate * 0.999) h)
    let fc := if last then 1e300 else f c
    if fc < 0 then return fc
    if keen && fb ≤ fa && fb ≤ fc && fb < rate * (c - a) then
      -- (Where it is level there is nothing to find, as all along a flat end that goes along itself.)
      let mid := b; let low := fb
      let level := fun (x fx : Float) => fx - low ≤ tiny && f ((mid + x) / 2) ≥ low - tiny
      if !(level a fa || level c fc) then
        let y := dip f a b c fb
        if y < 0 then return y
        best := min best y
    if last then break
    best := min best fc
    a := b; fa := fb; b := c; fb := fc
  return best

/-- A piece of a path, and the box the body keeps to along it; and the box it keeps to in a frame of its own, square to what it
turns about or along where it goes: that of a thin sweep that stands aslant is thin too. -/
structure Pass where
  m : Motion
  box : Pt × Pt
  f : Frame
  own : Pt × Pt
deriving Inhabited

/-- That of a motion, by the corners of a box the body is in. -/
def Pass.of (m : Motion) (corners : Array Pt) : Pass :=
  let rows := corners.map fun (p : Pt) => (Array.range 33).map fun (i : Nat) => m.move (i.real / 32) p
  let l := rows[0]!
  let d := l[8]! - l[0]!; let z := d.cross (l[16]! - l[8]!)
  let z := if z.len > 1e-6 * d.dot d then z else d
  let f : Frame := if z.len > 0 then Frame.along l[0]! z else {}
  ⟨m, boxed rows, f, boxed (rows.map fun (l : Array Pt) => l.map f.back)⟩

/-- Whether all within `r` of a place is in both. -/
def Pass.holds (x : Pass) (p : Pt) (r : Float) : Bool :=
  let g : Pt := ⟨r, r, r⟩
  outOf (x.box.1 + g, x.box.2 - g) p == 0 && outOf (x.own.1 + g, x.own.2 - g) (x.f.back p) == 0

/-- How far a place is out of both, at the least. -/
def Pass.out (x : Pass) (p : Pt) : Float :=
  let e := outOf x.box p
  max e (outOf x.own (x.f.back p))

/-- The least of that along any of some pieces; of one whose boxes a place is out of, how far that is. -/
def lowestOf (l : Array Pass) (side : Pt → Float) (r step : Float) (keen : Bool) (p : Pt) : Float := Id.run do
  let mut best := 1e300
  for x in l do
    let e := x.out p
    best := min best (if e > 0 && e + r ≥ 0 then e + r else x.m.lowest side p r step keen)
    if best < 0 then break
  return best

/-- The same of all the pieces at a place, with `tree` of their boxes: first of those whose box it is in, then of those whose
box is nearer than that comes to. -/
def lowestIn (l : Array Pass) (tree : Boxes) (side : Pt → Float) (step : Float) (p : Pt) : Float :=
  let best := lowestOf ((tree.about p 0).map fun i => l[i]!) side 0 step true p
  if best < 0 then best else (tree.about p best).foldl (init := best) fun (m : Float) (i : Nat) =>
    if outOf (l[i]!).box p > 0 then min m ((l[i]!).out p) else m

/-- A place of a curve that `has` something, looked for in halves, down to `stop`. `about` is what is to be known within so far of
a place, from what was about more: nothing, if no place there has it for sure. (Not asked where only the last halves are left,
which cost no more than that.) -/
def Path.above {α : Type} (f : Path) (about : α → Pt → Float → Option α) (has : α → Pt → Bool) (stop : Float) :
    Nat → α → Float → Float → Option Pt
  | 0, _, _, _ => none
  | n + 1, a, t, h =>
    let p := f t
    if has a p then some p else
      let r := 1.2 * max (f (t - h) - p).len (f (t + h) - p).len
      if r ≤ stop then none else
        match (if r > 2 * stop then about a p r else some a) with
        | none => none
        | some a =>
          match above f about has stop n a (t - h / 2) (h / 2) with
          | some p => some p
          | none => above f about has stop n a (t + h / 2) (h / 2)

/-- What is found of something on a sheet: places of it, and the least and the greatest numbers it may be between. -/
structure Bare where
  l : Array Pt := #[]
  lo : Float × Float := (1, 1)
  hi : Float × Float := (0, 0)

def Bare.over (x : Bare) (u v h k : Float) : Bare :=
  { x with lo := (min x.lo.1 (u - h), min x.lo.2 (v - k)), hi := (max x.hi.1 (u + h), max x.hi.2 (v + k)) }

/-- What there is of something on a sheet within a box, and in what `within` tells how far a place is out of: of the part of
its numbers about `(u, v)` with half sides `h` and `k`, of each part no larger than `fine` that `has` it, its corners and its
middle, until there are `most`; after that only how far it may go. One that has none is halved, the longer way first, down to
`stop`. `about` is what is to be known within so far of a place, from what was about more: nothing, if the part has none for
sure. -/
def Skin.bare {α : Type} (s : Skin) (box : Pt × Pt) (within : Pt → Float) (fine stop : Float) (most : Nat)
    (about : α → Pt → Float → Option α) (has : α → Float → Float → Float → Float → Bool) : Nat → α → Float → Float → Float → Float → Bare → Bare
  | 0, _, u, v, h, k, out => out.over u v h k
  | n + 1, a, u, v, h, k, out =>
    let enough : Bool := out.l.size ≥ most
    if enough && out.lo.1 ≤ u - h && out.lo.2 ≤ v - k && u + h ≤ out.hi.1 && v + k ≤ out.hi.2 then out else
    let p := s.at_ u v
    let rim := #[(-1.0, -1.0), (1.0, -1.0), (1.0, 1.0), (-1.0, 1.0), (0.0, -1.0), (1.0, 0.0), (0.0, 1.0), (-1.0, 0.0)].map
      fun ((a, b) : Float × Float) => s.at_ (u + a * h) (v + b * k)
    let r := 1.2 * rim.foldl (fun m q => max m (q - p).len) 0
    if outOf box p > r || within p > r then out else
    match about a p r with
    | none => out
    | some a =>
      if !enough && r ≤ fine && outOf box p == 0 && has a u v h k then
        { out.over u v h k with l := out.l ++ ((rim.extract 0 4).push p).filter fun q => outOf box q == 0 }
      else if r ≤ stop then out.over u v h k else
        -- (By its middle: one that goes all round ends where it begins.)
        let long := (rim[5]! - p).len + (p - rim[7]!).len; let wide := (rim[6]! - p).len + (p - rim[4]!).len
        let us := if wide > 2 * long then #[(u, h)] else #[(u - h / 2, h / 2), (u + h / 2, h / 2)]
        let vs := if long > 2 * wide then #[(v, k)] else #[(v - k / 2, k / 2), (v + k / 2, k / 2)]
        us.foldl (init := out) fun (out : Bare) ((u, h) : Float × Float) => vs.foldl (init := out) fun (out : Bare) ((v, k) : Float × Float) =>
          bare s box within fine stop most about has n a u v h k out

/-- What shows of a sheet of a body where one motion ends and another begins is between where the body stops going out by the
first and where it begins to by the second, which may be narrow. The place half way between those, if there is one within
`h` and `k` of some numbers, and how far from it on its numbers they are. -/
def Skin.between (s : Skin) (a b : Motion) (u v h k : Float) : Option (Float × Float × Float × Float) := Id.run do
  let both := fun (u v : Float) =>
    let q := s.at_ u v; let n := (s.normal u v).unit
    ((a.own 1 q).unit.dot n, (b.own 0 q).unit.dot n)
  let sum := fun (u v : Float) => let (x, y) := both u v; x + y
  let mut x := u; let mut y := v; let mut rate := 0.0
  for _ in [0:4] do
    let e := 1e-5
    let du := (sum (x + e) y - sum (x - e) y) / (2 * e); let dv := (sum x (y + e) - sum x (y - e)) / (2 * e)
    rate := (du * du + dv * dv).sqrt
    let off := sum x y / (rate * rate)
    x := x - off * du; y := y - off * dv
    if !((x - u).abs ≤ h && (y - v).abs ≤ k) then return none
  let (f, g) := both x y
  -- (Where it only goes along itself there is nothing between.)
  if !((f - g).abs > 1e-6) then return none
  let far := (f - g).abs / rate
  return some (x, y, min h far, min k far)

/-- The same of a ball: the part of it between the two half circles what either motion draws of it begins and ends at, so that it
has its borders with that. None if the ball goes on the same way, or straight back. -/
def Skin.lune (s : Skin) (a b : Motion) : Option Skin := match s.form with
  | .ball o r =>
    let x := (a.own 1 o).unit; let y := (b.own 0 o).unit; let z := x.cross y
    if !(z.len > 1e-9) then none else
      let z := z.unit; let f := (x.cross z).unit; let g := (y.cross z).unit
      some ⟨fun u v => let t := pi * (v - 0.5); o + ((turnTo f g u).smul t.cos + z.smul t.sin).smul r, s.form⟩
  | _ => none

/-- Whether a place is on a sheet, looked for from the nearest of its patches: of those that may come there. -/
def Skin.bears (s : Skin) (g : Grid) (tol : Float) (p : Pt) : Bool :=
  if outOf (g.lo, g.hi) p > tol then false else
    let l := g.cells.filter fun (c : Patch) =>
      outOf (c.lo, c.hi) p ≤ tol && (let h := (p - c.p).dot c.n; c.low - tol ≤ h && h ≤ c.high + tol)
    if l.isEmpty then false else
      let c := l.foldl (fun (c d : Patch) => if (d.p - p).len < (c.p - p).len then d else c) l[0]!
      let (u, v) := s.foot p c.u c.v
      (s.at_ u v - p).len < tol

/-- The frame a motion that bends nothing brings the plain one to: the same motion in one step. -/
def Frame.moved (put : Pt → Pt) : Frame :=
  let o := put ⟨0, 0, 0⟩; ⟨o, put ⟨1, 0, 0⟩ - o, put ⟨0, 1, 0⟩ - o, put ⟨0, 0, 1⟩ - o⟩

/-- Whether a sheet of a body may have a face where one piece of a path ends and the next begins: by how fast the sheet goes
out at 9 by 9 places of it, along the one and along the other. Where it comes in at the end of the first, or goes out at
the beginning of the second, the body passes through what is outside it. If it goes on as it went, only what goes along
itself is left. -/
def stands (a b : Array Float) : Bool :=
  let l := a.zip b
  let c := l.foldl (init := 0.0) (fun s (x, y) => s + x * y) / (l.foldl (init := 0.0) (fun s (_, y) => s + y * y) + 1e-300)
  let on : Bool := c > 0 && l.all fun (x, y) => (x - c * y).abs < 1e-7
  (Array.range 64).any fun i =>
    let k := i / 8 * 9 + i % 8
    let four := fun (l : Array Float) => #[l[k]!, l[k + 1]!, l[k + 9]!, l[k + 10]!]
    -- (With some more for what bulges between the places.)
    let most := fun (l : Array Float) => let hi := l.foldl max l[0]!; hi + 0.25 * (hi - l.foldl min l[0]!)
    if on then (four a ++ four b).all fun x => x.abs < 1e-7
    else !(most (four a) < -1e-7) && !(most ((four b).map fun x => -x) < -1e-7)

/-- What a body passes through along a path, each piece of it a motion the body sees as the same all the time. If it is to
be put to something, only as much as there is in the box the sheets of that are in; and only the sheets that come to what is
`within`, if that tells how far a place is out of it at the least: as a part does that all of it is worked out by. -/
def Shape.along (body : Shape) (path : Array Motion) (other : Array Skin := #[]) (within : Pt → Float := fun _ => -1) : Shape :=
  let (lo, hi) := boxed (body.skins.flatMap Skin.rows)
  let size := (hi - lo).len; let fine := size / 16; let near := size * 1e-7
  let corners := #[lo.x, hi.x].flatMap fun x => #[lo.y, hi.y].flatMap fun y => #[lo.z, hi.z].map fun z => (⟨x, y, z⟩ : Pt)
  let big : Pt := ⟨1e300, 1e300, 1e300⟩; let pad : Pt := ⟨near, near, near⟩
  let room := if other.isEmpty then (-big, big) else boxed (other.flatMap Skin.rows)
  let path := straightened path corners (1e-6 * near)
  let all := (path.map fun (m : Motion) => Pass.of m corners).filter
    fun x => meets x.box.1 x.box.2 room.1 room.2
  let boxes := Boxes.of (all.map fun x => x.box)
  let count := Array.range all.size
  -- A piece that is another moved as a whole draws what that does, so moved: the first of those for each.
  let carry := fun (a b : Motion) (p : Pt) => b.move 0 (a.back 0 p)
  let like := fun (a b : Motion) => #[0.37, 1.0].all fun t => corners.all fun p => (b.move t p - carry a b (a.move t p)).len < 1e-3 * near
  let first := (count.map fun i => Task.spawn fun _ => ((Array.range i).find? fun j => like (all[j]!).m (all[i]!).m).getD i).map Task.get
  -- Places of the body's sheets, with the way out there.
  let spots := body.skins.map fun s =>
    let sign : Float := if s.looksOut body.side (size * 1e-5) then 1 else -1
    let at_ := fun (k : Nat) => max 1e-3 (min (1 - 1e-3) (k.real / 8))
    (Array.range 81).map fun i => let (u, v) := (at_ (i / 9), at_ (i % 9)); (s.at_ u v, (s.normal u v).unit.smul sign)
  -- What each draws, and how fast the body goes out at those places, as a share of its speed.
  let drawn := (count.map fun i => Task.spawn fun _ =>
    if first[i]! != i then ((#[], #[]) : Array Skin × Array (Array Float)) else
      let m := (all[i]!).m
      let ways := spots.map fun l => l.map fun (q, n) => let w := m.own 0.5 q; (w.dot n, w.len)
      let speed := ways.foldl (fun k l => l.foldl (fun k x => max k x.2) k) 0.0
      let still : Bool := speed < 1e-9 * size
      (if still then #[] else (m.steady body true (few := true)).skins, ways.map fun l => l.map fun x => if still then 0.0 else x.1 / speed)).map Task.get
  let ways := count.map fun i => (drawn[first[i]!]!).2
  -- (Of a wall there is no such place.)
  let none' : Float → Float → Float → Float → Option (Float × Float × Float × Float) := fun _ _ _ _ => none
  let walls := count.flatMap fun i =>
    let j := first[i]!; let x := all[i]!; let put := (Frame.moved (carry (all[j]!).m x.m)).put
    (drawn[j]!).1.map fun s => (if j = i then s else (⟨fun u v => put (s.at_ u v), s.form.map put⟩ : Skin), x.box, none', some i)
  -- The body where pieces begin and end; where one goes on from another it stands once.
  let none_ := spots.map fun l => l.map fun _ => 0.0
  let joints := (Array.range (all.size + 1)).flatMap fun i =>
    let one := if i = 0 then none else some ((all[i - 1]!).m.move 1, ways[i - 1]!)
    let two := if i = all.size then none else some ((all[i]!).m.move 0, ways[i]!)
    match one, two with
    | some (f, a), some (g, b) =>
      if corners.all fun p => (f p - g p).len < 1e-3 * near then #[(f, a, b, true, i)]
        else #[(f, a, none_, false, i), (g, none_, b, false, i)]
    | some (f, a), none => #[(f, a, none_, false, i)]
    | none, some (g, b) => #[(g, none_, b, false, i)]
    | none, none => #[]
  let oneBall := fun (s t : Skin) => match s.form, t.form with
    | .ball o r, .ball o' r' => (o - o').len < near && (r - r').abs < near
    | _, _ => false
  let ends := joints.flatMap fun (put, a, b, goesOn, i) =>
    let put := (Frame.moved put).put
    let l := (Array.range body.skins.size).filter fun k => stands a[k]! b[k]!
    l.filterMap fun k =>
      let s := body.skins[k]!
      let lune := if goesOn then s.lune (all[i - 1]!).m (all[i]!).m else none
      -- (One for all the sheets a ball has; and none where its two borders are as one.)
      if lune.any (fun t => (t.at_ 0 0.5 - t.at_ 1 0.5).len < near) || lune.isSome && l.any (fun j => j < k && oneBall body.skins[j]! s) then none else
        let s := lune.getD s
        -- What shows of one may be too narrow to be come by if the two ways are much the same.
        let narrow : Bool := goesOn && lune.isNone && (a[k]!.zip b[k]!).all fun ((x, y) : Float × Float) => (x - y).abs < 0.5
        some ((⟨fun u v => put (s.at_ u v), s.form.map put⟩ : Skin), room, if narrow then s.between (all[i - 1]!).m (all[i]!).m else none', (none : Option Nat))
  -- Each with the box it can have a face in and places of it there, if it comes there, the largest first.
  let found : Array (Skin × Grid × (Pt × Pt) × Array Pt × (Float → Float → Float → Float → Option (Float × Float × Float × Float)) × Option Nat) :=
    ((walls ++ ends).map fun (s, box, mid, from_) => Task.spawn fun _ =>
      let (lo, hi) := (upper box.1 room.1 - pad, lower box.2 room.2 + pad)
      if !meets lo hi lo hi then none else
        let x := s.bare (lo, hi) within (4 * fine) (fine / 8) 1000000 (fun _ _ _ => some ()) (fun _ _ _ _ _ => true) 32 () 0.5 0.5 0.5 0.5 {}
        if x.lo.1 > x.hi.1 then none else
          let g := s.grid (4 * fine)
          let (lo, hi) := (upper (g.lo - pad) lo, lower (g.hi + pad) hi)
          if !meets lo hi lo hi then none else some (s, g, (lo, hi), x.l, mid, from_)).filterMap Task.get
  let found := found.qsort fun (_, _, a, _) (_, _, b, _) => (a.2 - a.1).len > (b.2 - b.1).len
  let tree := Boxes.of (found.map fun (_, _, box, _) => box)
  let kept := ((Array.range found.size).map fun (i : Nat) => Task.spawn fun _ =>
    let (s, g, box, whole, mid, from_) := found[i]!
    -- One that lies on one before it, all there is of it in its box, is that one's.
    let on := fun (j : Nat) (p : Pt) => let (t, h, b, _) := found[j]!; (outOf b p ≤ near && t.bears h near p : Bool)
    let twice := whole[0]?.any fun (p : Pt) => (tree.about p near).any fun (j : Nat) => j < i && whole.all (on j)
    if twice then (s, g, box, (#[] : Array Pt), false) else
      -- Of a square only the pieces count that come near it. It has no face if one has it all within.
      let about := fun (l : Array Pass) (p : Pt) (r : Float) =>
        let l := l.filter fun (x : Pass) => x.out p ≤ r
        if l.any fun (x : Pass) => x.holds p r && x.m.lowest body.side p r (max (r / 4) (fine / 32)) false < 0 then none else some l
      let g' : Pt := ⟨fine, fine, fine⟩
      let those := boxes.meeting (box.1 - g') (box.2 + g')
      let mine := those.map fun (j : Nat) => all[j]!
      -- (At three places not in one line: one that only touches the rest along a curve has none.)
      let shows := fun (l : Array Pass) (u v h k : Float) => #[(0.0, 0.0), (0.31, 0.0), (0.0, 0.31)].all fun ((a, b) : Float × Float) =>
        (lookAt s (lowestOf l body.side 0 (fine / 4) true) (u + a * h) (v + b * k) near).isSome
      let has := fun (l : Array Pass) (u v h k : Float) => shows l u v h k || match mid u v h k with
        | some (u, v, h, k) => shows l u v h k
        | none => false
      let flat_ : Bool := match s.form with | .plane _ _ => true | _ => false
      let look := fun (most : Nat) (x : Bare) => s.bare box within fine (fine / 8) most about has 32 mine 0.5 0.5 0.5 0.5 x
      let x := look 1 (if flat_ then { lo := (0, 0), hi := (1, 1) } else {})
      -- What a wall shows may be narrower than that all along where it goes on into the next it draws: there it shows on the
      -- border, where that is out of all other pieces. (Not on the borders where the piece begins and ends: the next stands there.)
      let rim_ : Option Pt := match x.l.isEmpty, from_ with
        | true, some k =>
          let others := (those.filter fun (j : Nat) => j != k).map fun (j : Nat) => all[j]!
          let reach := fun (l : Array Pass) (p : Pt) (r : Float) => if outOf box p > r || within p > r then none else about l p (max r near)
          let bared := fun (l : Array Pass) (p : Pt) => outOf box p == 0 && within p ≤ 0 &&
            lowestOf l body.side 0 (fine / 32) true p > near && !((all[k]!).m.lowest body.side p near (fine / 32) true < 0)
          (#[0, 1] : Array Nat).findSome? fun (side : Nat) => Path.above (s.border side) reach bared (fine / 64) 16 others 0.5 0.5
        | _, _ => none
      let x : Bare := match rim_ with | some p => { x with l := #[p] } | none => x
      if flat_ || x.l.isEmpty then (s, g, box, x.l, false) else
      -- (Of one that shares its surface with another all its face is looked for, to see whether others have that.)
      let shares := (Array.range 25).any fun k =>
        let p := s.at_ (((k / 5).real + 0.5) / 5) (((k % 5).real + 0.5) / 5)
        outOf box p == 0 && (tree.about p near).any fun (j : Nat) => j != i && on j p
      if rim_.isNone && shares then (s, g, box, (look 1000000 {}).l, false) else
        let (a, c) := x.lo; let (b, d) := x.hi
        let s : Skin := ⟨fun u v => s.at_ (a + (b - a) * u) (c + (d - c) * v), s.form⟩
        (s, s.grid (4 * fine), box, x.l, true)).map Task.get
  let kept := kept.filter fun (_, _, _, l, _) => !l.isEmpty
  -- One flat sheet for each plane, over all that has a face on it.
  let planes := kept.foldl (init := (#[] : Array (Pt × Pt × Pt × Pt))) fun acc (s, _, (lo, hi), _, _) => match s.form with
    | .plane o z =>
      (match acc.findIdx? fun (o', z', _, _) => (z.cross z').len < 1e-9 && ((o - o').dot z).abs < near with
        | some i => acc.modify i fun (o', z', a, b) => (o', z', lower a lo, upper b hi)
        | none => acc.push (o, z, lo, hi))
    | _ => acc
  let flats := planes.map fun (o, z, lo, hi) =>
    let c := (lo + hi).smul 0.5; let c := c - z.smul ((c - o).dot z)
    let x := z.across.smul 0.8 + (z.cross z.across).smul 0.6
    let wide := 0.53 * (hi - lo).len + 2 * fine
    flat (c + x.smul (0.0123 * fine)) (x.smul wide) ((z.cross x).smul wide)
  -- Of the others none whose faces all lie on those that stay, the smallest asked first.
  let rest := kept.filter fun (s, _) => match s.form with | .plane _ _ => false | _ => true
  let tree := Boxes.of (rest.map fun (_, h, _) => (h.lo, h.hi))
  -- (One whose surface no other has stays.)
  let on := ((Array.range rest.size).map fun i => Task.spawn fun _ =>
    let (_, _, _, l, alone) := rest[i]!
    if alone then (#[#[]] : Array (Array Nat)) else
      l.map fun p => (tree.about p near).filter fun j => let (t, h, _) := rest[j]!; j != i && t.bears h near p).map Task.get
  let stays := (Array.range rest.size).foldr (init := Array.replicate rest.size true) fun i stays =>
    if (on[i]!).all fun l => l.any fun j => stays[j]! then stays.set! i false else stays
  let sheets := (Array.range rest.size).filterMap fun i => if stays[i]! then some (rest[i]!).1 else none
  ⟨flats ++ sheets, fun p => lowestIn all boxes body.side (fine / 4) p, false⟩

end LeanKernel.Net
