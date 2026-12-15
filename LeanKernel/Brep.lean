/-
A recipe made into its boundary: faces on surfaces, each bounded by edges that lie on it.

Every curve two surfaces cross in is cut where a third meets it. Along a piece between two
cuts no surface changes sides, so one point of it tells the piece: on each surface that holds
it, the boundary is there to its left, to its right, both or neither, and it is an edge where
the two differ. (`cadrs/lean/BRep/Trim.lean`: one decision a piece.) The sides are told at a
point a step off the edge as small as one likes, by the signs of exact jets.
-/
import LeanKernel.Solid
namespace LeanKernel

/-- An edge's part in a face: the face's surface, whether the face looks out of that surface,
and whether the edge runs the curve's way with the face on its left, seen from outside. -/
structure Use where
  surf : Nat
  out : Bool
  fwd : Bool
deriving BEq, DecidableEq, Repr, Inhabited

/-- A piece of a curve between two places; a whole circle where there are none. -/
structure Edge where
  curve : Curve
  ends : Option (Curve.At × Curve.At)
  uses : List Use
  /-- Where its ends are, if they are known only nearly: the corners they share with others. -/
  tips : Option (P3 × P3) := none
deriving Repr, Inhabited

structure Brep where
  surfs : List Surf
  edges : List Edge
  /-- The whole surfaces that are faces, with no edge: balls and rings. -/
  whole : List (Nat × Bool)
deriving Repr, Inhabited

/-- Put in order by an exact test, equal ones once. -/
def insertBy {α : Type} (lt : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: rest => if lt x y then x :: y :: rest else if lt y x then y :: insertBy lt x rest else y :: rest

def sortBy {α : Type} (lt : α → α → Bool) (l : List α) : List α := l.foldr (insertBy lt) []

/-- Turns in order from 0 up to a whole one. -/
def turnLt (a b : Surd × Surd) : Bool :=
  let half := fun (a : Surd × Surd) =>
    let s := a.2.sign
    if s > 0 || s = 0 && a.1.sign > 0 then 0 else 1
  let x := half a; let y := half b
  if x ≠ y then x < y else (a.1 * b.2 - a.2 * b.1).sign > 0

/-- The turn from `a` to `b`. -/
def turnFrom (a b : Surd × Surd) : Surd × Surd :=
  (a.1 * b.1 + a.2 * b.2, a.1 * b.2 - a.2 * b.1)

/-- Rational places round a circle, `√`-free: `n` of them to each of eight parts. -/
def spots (n : Nat) : List (Surd × Surd) :=
  ((List.range n).map fun k =>
    let t : Rat := mkRat ((2 * k + 1 : Nat) : Int) (2 * n)
    let d := 1 + t * t
    let c := (1 - t * t) / d
    let s := 2 * t / d
    [(c, s), (s, c), (-c, s), (-s, c), (c, -s), (s, -c), (-c, -s), (-s, -c)]).flatten.map
      fun (c, s) => (Surd.ofRat c, Surd.ofRat s)

/-- A place strictly between two turns, going up from `a` to `b`. -/
def between (a b : Surd × Surd) : Option (Surd × Surd) :=
  let to := turnFrom a b
  let whole := to.2.isZero && to.1.sign > 0
  -- (About half way, where it is less than half a turn.)
  let half : Option (Surd × Surd) := if to.2.sign ≤ 0 then none else
    let x := Iv.ofSurd (a.1 + b.1); let y := Iv.ofSurd (a.2 + b.2)
    let len := Iv.sqrtHi ((x * x + y * y).hi)
    let at_ := fun (x y : Rat) =>
      let t := y / (len + x)
      let t := mkRat (t * (10 ^ 30 : Nat)).floor (10 ^ 30)
      let d := 1 + t * t
      ((1 - t * t) / d, 2 * t / d)
    let (c, s) := if x.lo ≥ 0 then at_ x.lo y.lo else let (c, s) := at_ (-x.lo) (-y.lo); (-c, -s)
    let m := (Surd.ofRat c, Surd.ofRat s)
    let z := turnFrom a m
    if turnLt (1, 0) z && turnLt z to then some m else none
  if half.isSome && !((spots 1 ++ spots 2 ++ spots 4).any fun m => let x := turnFrom a m; turnLt (1, 0) x && turnLt x to) then half else
  [1, 2, 4, 16, 64, 1024].findSome? fun n => (spots n).find? fun m =>
    let x := turnFrom a m
    !(x.2.isZero && x.1.sign > 0) && (whole || turnLt x to)

/-- A number strictly between two, about half way, in as few digits as tell it from both: what is worked out there is
no longer than it must be. -/
def amid (a b : Surd) : Surd :=
  let m := (a + b) * Surd.ofRat (1 / 2)
  -- (Steps of no more than a quarter of what is between them.)
  let wide := (Iv.ofSurd (b - a)).lo
  let k : Nat := if 0 < wide then (1 / wide).ceil.toNat.log2 + 3 else 0
  let q := Surd.ofRat (mkRat ((Iv.ofSurd m).lo * (2 ^ k : Nat)).floor (2 ^ k))
  if Surd.lt a q && Surd.lt q b then q else m

namespace Brep

/-- What a recipe says by as few of the sides as tell it: each is asked for only where those before it leave it open. -/
def tell (within : Nat → Option Bool) : Rule → Option Bool
  | .lit i flip => (within i).map fun (x : Bool) => x != flip
  | .all l => all l
  | .or a b => match tell within a with
    | some true => some true
    | x => match tell within b with
      | some true => some true
      | some false => x
      | none => none
  | .and a b => match tell within a with
    | some false => some false
    | x => match tell within b with
      | some false => some false
      | some true => x
      | none => none
  | .but a b => match tell within a with
    | some false => some false
    | x => match tell within b with
      | some true => some false
      | some false => x
      | none => none
where
  all : List (Nat × Bool) → Option Bool
    | [] => some true
    | (i, flip) :: rest => match within i with
      | some x => if x != flip then all rest else some false
      | none => match all rest with
        | some false => some false
        | _ => none

/-- What a recipe says where some sides are not told: an answer only if all ways agree. -/
def settle (rule : Rule) (within : Nat → Option Bool) (n : Nat) : Option Bool :=
  (tell within rule).orElse fun _ =>
  let unknown := (List.range n).filter fun i => (within i).isNone
  let rec go : List Nat → (Nat → Bool) → Option Bool
    | [], f => some (rule.eval f)
    | i :: rest, f =>
      match go rest (fun j => if j = i then true else f j),
        go rest (fun j => if j = i then false else f j) with
      | some a, some b => if a = b then some a else none
      | _, _ => none
  if unknown.length > 6 then none else go unknown fun i => (within i).getD false

/-- Whether the recipe is shown to say the same on either side of surface `i`, whichever sides of
the surfaces not told are taken. -/
def idle (rule : Rule) (within : Nat → Option Bool) (n i : Nat) : Bool :=
  if (within i).isSome then true else
    let unknown := (List.range n).filter fun j => j ≠ i && (within j).isNone
    let rec go : List Nat → (Nat → Bool) → Bool
      | [], f => rule.eval (fun j => if j = i then true else f j) = rule.eval (fun j => if j = i then false else f j)
      | k :: rest, f => go rest (fun j => if j = k then true else f j) && go rest (fun j => if j = k then false else f j)
    unknown.length ≤ 6 && go unknown fun j => (within j).getD false

/-- Whether some surfaces are shown to share no point that matters in a place, by halving its
box: the search of `lean/BRep/Search.lean` in cadrs. A box is cleared where the enclosure over
it of any one's polynomial has no zero, where it is beyond a plane, or where one of the surfaces `turn`
bounds nothing all over it, or all but one of `holders` bound nothing there (so that no edge runs
along the curve they share). `budget` boxes are looked at at most. -/
def apart (tab : List Surf) (rule : Rule) (l turn : List Surf) (planes : List (P3 × Surd)) (budget : Nat) (b : Box)
    (holders : List Surf := []) : Bool :=
  let n := tab.length
  let turn := tab.zipIdx.filterMap fun (s, i) => if turn.contains s then some i else none
  let holders := tab.zipIdx.filterMap fun (s, i) => if holders.contains s then some i else none
  let rec go : Nat → Nat → Array (Option Bool) → Box → Option Nat
    | 0, _, _, _ => none
    | _, 0, _, _ => none
    | fuel + 1, left + 1, known, b =>
      let p := b.ivs
      if l.any (fun s => !(s.poly p).hasZero) || planes.any (fun (n, d) => ((Surf.plane n d).poly p).lo > 0) then some left
      else
        let known := ((known.toList.zip tab).map fun (k, s) => k.or (s.sideIv p)).toArray
        let rests := idle rule (fun i => (known[i]?).join) n
        if turn.any rests || (holders.length ≥ 2 && (holders.filter fun i => !rests i).length ≤ 1) then some left
        else b.halves.foldl (fun left b => left.bind fun left => go fuel left known b) (some left)
  (go 40 budget (Array.replicate n none) b).isSome

/-- Whether surface `i` is the boundary where the others' sides are as given: not at all, or
with the solid within it (`some true`) or out of it. -/
def faceAt (rule : Rule) (n i : Nat) (within : Nat → Option Bool) : Option (Option Bool) := do
  let a ← settle rule (fun j => if j = i then some true else within j) n
  let b ← settle rule (fun j => if j = i then some false else within j) n
  return if a = b then none else some a

def told (s : Int) : Option Bool := if s < 0 then some true else if s > 0 then some false else none

def byTwos {α : Type} : List α → List (List α)
  | x :: y :: rest => [x, y] :: byTwos rest
  | l => l.map ([·])

/-- The faces about a piece by twos, each two with nothing but solid between them: so that it can be an edge
once for each two, with a face on either side. Two that are one face going on are no edge. `before o x y` is
whether the face `x` is come to before `y`, going round the edge's way from `o`. (So the solid begins at a face
the edge runs back along and ends at the next.) Where that is not told they are one edge if there are but two. -/
def byWedge {α : Type} (before : α → α → α → Bool) (l : List (Use × α)) : Res (List Use) := do
  let goesOn := fun (u v : Use) => u.surf == v.surf && u.out == v.out
  let round : List Use := match l with
    | (_, o) :: _ :: _ :: _ => (sortBy (fun x y => before o x.2 y.2) l).map (·.1)
    | _ => []
  let twos := byTwos (match round with | u :: rest => if u.fwd then rest ++ [u] else round | [] => [])
  if round.length = l.length && twos.all (fun (l : List Use) => match l with | [u, v] => !u.fwd && v.fwd | _ => false) then
    let key := fun (l : List Use) => (l.map fun u => 2 * u.surf + u.out.toNat).headD 0
    return (sortBy (fun a b => key a < key b) (twos.filter fun (l : List Use) => match l with | [u, v] => !goesOn u v | _ => true)).flatten
  let bent := (l.map (·.1)).filter fun u => (l.filter fun v => goesOn u v.1).length < 2
  if bent.length > 2 then throw "faces that meet along an edge too closely to be told apart"
  return bent

/-- A piece's part in the faces about it, told at a point of it. -/
def usesAt (tab : List Surf) (rule : Rule) (on : List Nat) (p way : P3) : Res (List Use) := do
  let n := tab.length
  -- (Not on one whose polynomial is zero there but not its own side: a cone's other half.)
  let on := on.filter fun i => ((tab[i]?).map (·.side p)) = some 0
  -- (Each told once it is asked for.)
  let far : Array (Thunk (Option Bool)) := (tab.zipIdx.map fun ((s, i) : Surf × Nat) =>
    Thunk.mk fun _ => if on.contains i then none else told (s.side p)).toArray
  let uses ← on.mapM fun i => do
    let some s := tab[i]? | throw "no such surface"
    let d := (s.grad p).cross way
    let at_ := fun (d : P3) =>
      let q := s.step p d
      -- (Each told once, however often the recipe asks for it.)
      let near : List (Nat × Option Bool) := (on.filter (· ≠ i)).filterMap fun j => (tab[j]?).map fun t => (j, told (t.sideJet q))
      faceAt rule n i fun j => match near.lookup j with
        | some side => side
        | none => (far[j]?).bind fun (t : Thunk (Option Bool)) => t.get
    match at_ d, at_ (-d) with
    | some l, some r =>
      -- (`d` is to the left of the curve's way seen from out of the surface.)
      return (match l with | some out => [((⟨i, out, out⟩ : Use), s, d)] | none => []) ++
        (match r with | some out => [(⟨i, out, !out⟩, s, -d)] | none => [])
    | _, _ => throw s!"two surfaces touch too closely to be told apart, about {p}"
  byWedge (fun (_, o) (s, a) (t, b) =>
    let turn := fun (a : P3) => (o.dot a, (o.cross a).dot way)
    -- (Where they set out alike, by which side of `b`'s surface the other bends to.)
    turnLt (turn a) (turn b) ||
      (!turnLt (turn b) (turn a) && t.sideJet (s.step p a) * ((t.grad p).dot (way.cross b)).sign < 0)) uses.flatten

/-- Which side of the surface `t` a step from `p` along `d` comes to, kept on `s`, in floats. -/
def sideNear (s t : Surf) (p d : F3) : Int :=
  let g := s.gradF p
  let bend := ((s.poly (alongF p d ⟨0, 0, 0⟩)).c2 : Float)
  let f : JetF := t.poly (alongF p d (g.smul (-(bend / g.dot g))))
  let size := F3.len (t.gradF p)
  let v : Int := if f.c1.abs > 1e-6 * size then (if f.c1 > 0 then 1 else -1)
    else if f.c2.abs > 1e-6 * size then (if f.c2 > 0 then 1 else -1) else 0
  match t with
  | .torus c _ R r =>
    let k := Surf.twice (α := Float) c R r p
    if R.sign < 0 then (if k < 0 then -v else 1) else if k < 0 then -1 else v
  | _ => v

/-- The way out of a surface at a point nearly on it. -/
def outward (s : Surf) (p : F3) : F3 :=
  match s with
  | .torus _ _ R _ => if R.sign < 0 then (s.gradF p).smul (-1) else s.gradF p
  | _ => s.gradF p

/-- The same of a piece known only nearly, in floats: that it is on the surfaces `on` is taken as
said, and of each other of them only which way it leaves it counts. -/
def usesNear (tab : List Surf) (rule : Rule) (on : List Nat) (p way : F3) : Res (List Use) := do
  let n := tab.length
  let here := F3.exact p
  let far : Array (Thunk (Option Bool)) := (tab.zipIdx.map fun ((s, i) : Surf × Nat) =>
    Thunk.mk fun _ => if on.contains i then none else told (s.side here)).toArray
  let uses ← on.mapM fun i => do
    let some s := tab[i]? | throw "no such surface"
    let d := F3.unit ((outward s p).cross way)
    let at_ := fun (d : F3) => faceAt rule n i fun j =>
      if on.contains j then (tab[j]?).bind fun t => told (sideNear s t p d)
      else (far[j]?).bind fun (t : Thunk (Option Bool)) => t.get
    match at_ d, at_ (d.smul (-1)) with
    | some l, some r =>
      return (match l with | some out => [((⟨i, out, out⟩ : Use), s, d)] | none => []) ++
        (match r with | some out => [(⟨i, out, !out⟩, s, d.smul (-1))] | none => [])
    | _, _ => throw s!"two surfaces touch too closely to be told apart, about {repr p}"
  byWedge (fun (_, o) (s, a) (t, b) =>
    -- (Any number of a whole turn or more keeps their order.)
    let turn := fun (a : F3) => let x := ((o.cross a).dot way).atan2 (o.dot a); if x < -1e-6 then x + 7 else x
    let by_ := turn b - turn a
    if by_.abs > 1e-6 then by_ > 0 else
      let g := (outward t p).dot (way.cross b)
      sideNear s t p a * (if g < 0 then -1 else 1) < 0) uses.flatten

/-! ### prototype: a number with how far off it may be -/

structure Near where
  x : Float
  off : Float
deriving Inhabited

namespace Near
def ulp : Float := 2.220446049250313e-16
@[inline] def rounded (x off : Float) : Near := ⟨x, off + ulp * x.abs⟩
instance : Arith Near where
  add a b := rounded (a.x + b.x) (a.off + b.off)
  sub a b := rounded (a.x - b.x) (a.off + b.off)
  mul a b := rounded (a.x * b.x) (a.x.abs * b.off + b.x.abs * a.off + a.off * b.off)
  of c := let x := Surd.float c; ⟨x, 4 * ulp * x.abs⟩
def given (c : Float) : Near := ⟨c, 4 * ulp * c.abs⟩
def sign (a : Near) : Int := if a.x > a.off then 1 else if a.x < -a.off then -1 else 0
end Near

/-- The least step, by doubling, from a number to one where the sign of `f` is told, each way, and those signs. -/
def doubt (f : Float → Near) (t unit most : Float) : Float × Int × Float × Int :=
  let one := fun (way : Float) =>
    let rec go : Nat → Float → Float × Int
      | 0, h => (h, 0)
      | n + 1, h => let s := (f (t + way * h)).sign; if s != 0 || h > most then (h, s) else go n (2 * h)
    go 60 (Near.ulp * (unit + t.abs))
  let (a, x) := one (-1); let (b, y) := one 1
  (a, x, b, y)

def lineAt (p v : P3) (t : Float) : V3 Near :=
  (V3.of p : V3 Near) + (V3.of v).smul ⟨t, 0⟩
def roundAt (c u w : P3) (t : Float) : V3 Near :=
  (V3.of c : V3 Near) + (V3.of u).smul (Near.rounded t.cos 0) + (V3.of w).smul (Near.rounded t.sin 0)

/-- Where on a curve of closed form: its number as a float, the space a step of one goes, and the point there. -/
def along? (g : Curve) : Option ((Curve.At → Float) × Float × (Float → V3 Near)) := match g with
  | .line p v => some ((fun | .t t => Surd.float t | _ => 0), F3.len (P3.float v), lineAt p v)
  | .circle c _ u w _ | .ellipse c u w =>
    some ((fun | .turn x y => Float.atan2 (Surd.float y) (Surd.float x) | _ => 0), max (F3.len (P3.float u)) (F3.len (P3.float w)), roundAt c u w)
  | _ => none

/-- The same of three numbers. -/
def Near.len (a : V3 Near) : Float := (a.x.x * a.x.x + a.y.x * a.y.x + a.z.x * a.z.x).sqrt

/-- A place of an arc settled onto its two surfaces, how far off it may be there, and the sine between the surfaces. -/
def placeOn (h : Arc) (a b : Held) (x : Float) : F3 × Float × Float :=
  let (p, v) := h.at_ x
  let q := Arc.settle a b p p (F3.unit v) (1e-5 * F3.len v)
  let at_ := fun (q : F3) (r : Float) => (⟨⟨q.x, r⟩, ⟨q.y, r⟩, ⟨q.z, r⟩⟩ : V3 Near)
  let n := a.grad q; let k := b.grad q
  let sin := F3.len (n.cross k) / (F3.len n * F3.len k)
  let off := fun (s : Held) (g : F3) => let f := s.poly (α := Near) Near.given (at_ q 0); (f.x.abs + f.off) / F3.len g
  (q, (off a n + off b k) / sin, sin)

def arcCut (h : Arc) (a b s : Held) (x : Float) : Float × Int × Float × Int :=
  doubt (fun x => let (q, r, _) := placeOn h a b x; s.poly (α := Near) Near.given ⟨⟨q.x, r⟩, ⟨q.y, r⟩, ⟨q.z, r⟩⟩) x 1 2

/-- How near two corners found in different ways are to be one. -/
def oneCorner : Float := 1e-6

def nearly (p q : P3) : Bool := F3.len (P3.float p - P3.float q) < oneCorner

/-- Pieces of one curve in turn, those that go on alike made one. -/
def joined : List (Curve.At × Curve.At × List Use) → List (Curve.At × Curve.At × List Use)
  | [] => []
  | (a, b, u) :: rest =>
    match joined rest with
    | (b', c, v) :: more => if b == b' && u = v then (a, c, u) :: more else (a, b, u) :: (b', c, v) :: more
    | [] => [(a, b, u)]

/-- The edges of one curve. It is cut also where `more` meet it: where two of one pair's curves
cross each other no third surface need pass. With them, the corners that are known only nearly. -/
def edgesOf (tab : Table) (rule : Rule) (g : Curve) (more : List Surf) : Res (List Edge × List P3) := do
  let usesAt := fun surfs rule on p way => (usesAt surfs rule on p way).mapError (s!"{·}, on the {g}")
  let usesNear := fun surfs rule on p way => (usesNear surfs rule on p way).mapError (s!"{·}, on the {g}")
  let surfs := tab.map (·.1)
  let knots := g.floats
  -- (Only the places the curve reaches tell. A line reaches a box where, for some `x` of that, `p - x` is along `v`.)
  let own : Place := ⟨g.box?, []⟩
  let line := match g with | .line p v => some ((V3.of p : V3 Iv), (V3.of v : V3 Iv)) | _ => none
  let past := fun (b : Box) => match line with
    | some (p, v) => let w := (p - b.ivs).cross v; !(w.x.hasZero && w.y.hasZero && w.z.hasZero)
    | none => false
  let seen := tab.zipIdx.filterMap fun ((s, l), i) =>
    let l := l.filterMap fun (a : Place) => if a.box.any past then none else own.meet a
    if l.isEmpty then none else some (s, l, i)
  let near := fun (s : Surf) (l : List Place) => do
    match g.meets s knots with
    | .ok m => return (m, false)
    | .error why =>
      let holders := surfs.filter fun t => match g.meets t knots with | .ok none => true | _ => false
      -- Where a surface it lies on crosses this one in flat curves, it meets it in their planes.
      let found := holders.findSome? fun t => match crossings t s with
        | .ok (some l) => do
          let flats ← l.mapM fun h => h.frame?.map fun (c, u, w) => let n := u.cross w; Surf.plane n (n.dot c)
          let m ← flats.mapM fun f => (g.meets f).toOption.join
          some (m.flatten.filter fun a => (s.poly (g.point a)).isZero)
        | _ => none
      if let some m := found then return (some m, false)
      -- No root says where: then nearly.
      match (l.map (·.box)).mapM id with
      | some (b :: rest) => return (some (g.meetsNear s (rest.foldl Box.join b)), true)
      | _ => throw s!"{why} [{g} / {s.told}]"
  let met ← seen.mapM fun (s, l, i) => do return (i, s, ← near s l)
  let rough := (met.filterMap fun (_, _, m, rough) => if rough then m else none).flatten
  let met0 := met
  let met := met.map fun (i, s, m, rough) => (i, s, if rough then some [] else m)
  let on := met.filterMap fun (i, _, m) => if m.isNone then some i else none
  let cuts := (met.filterMap fun (_, _, m) => m).flatten
  let cuts := cuts ++ ((← more.mapM fun (s : Surf) => g.meets s knots).filterMap id).flatten
  -- (A corner found nearly is left to one found exactly, or to one before it.)
  let same := fun (x y : Curve.At) => nearly (g.point x) (g.point y)
  let probe : Nat := match along? g with
    | none => 0
    | some (num, speed, at_) => met0.foldl (init := 0) fun n (_, s, m, r) => if !r then n else ((m : Option (List Curve.At)).getD []).foldl (init := n) fun n x =>
      let held := s.held
      let f := fun t => held.poly (α := Near) Near.given (at_ t)
      let (a, i, b, j) := doubt f (num x) 1 100
      let r := speed * max a b
      let n := dbgTrace s!"DOUBT {r.log10} signs {i} {j} of {s.kind} on {match g with | .line .. => "line" | .circle .. => "circle" | _ => "ellipse"}" fun _ => n + 1
      let n := cuts.foldl (init := n) fun n y =>
        let d := F3.len (P3.float (g.point x) - P3.float (g.point y))
        if d < 1e-2 then dbgTrace s!"EXACT {s.side (g.point y) == 0} {d.log10} within {r.log10} signs {i} {j} of {s.kind}" fun _ => n + 1 else n
      met0.foldl (init := n) fun n (_, t, m', r') => if !r' then n else ((m' : Option (List Curve.At)).getD []).foldl (init := n) fun n y =>
        let d := F3.len (P3.float (g.point x) - P3.float (g.point y))
        if d < 1e-2 && !(x == y) then
          let held := t.held
          let (a, i', b, j') := doubt (fun t => held.poly (α := Near) Near.given (at_ t)) (num y) 1 100
          dbgTrace s!"ROUGH {d.log10} within {(speed * (max a b) + r).log10} signs {i} {j} {i'} {j'} of {s.kind} and {t.kind}" fun _ => n + 1 else n
  let rough := rough.foldl (fun acc x => if cuts.any (same x) || acc.any (same x) then acc else x :: acc) []
  let cuts := cuts ++ rough
  let loose := rough.map g.point
  if probe > 100000000 then throw "no"
  let tips := met.filterMap fun (_, s, m) =>
    match m, s, g with
    | none, .cone c _ _, .line p v => some (Curve.At.t (v.dot (c - p) / v.dot v))
    | _, _, _ => none
  match g with
  | .line .. =>
    let ts := sortBy Surd.lt ((cuts ++ tips).filterMap fun | .t t => some t | _ => none)
    let use := fun t => usesAt surfs rule on (g.point (.t t)) (g.way (.t t))
    match ts, ts.getLast? with
    | first :: rest, some last =>
      if !((← use (first - 1)).isEmpty && (← use (last + 1)).isEmpty) then
        throw "the solid goes on without end"
      let parts ← (ts.zip rest).mapM fun (a, b) => do
        return (Curve.At.t a, Curve.At.t b, ← use (amid a b))
      return ((joined parts).filterMap fun (a, b, u) => if u.isEmpty then none else some ⟨g, some (a, b), u, none⟩, loose)
    | _, _ =>
      if !(← use 0).isEmpty then throw "the solid goes on without end"
      return ([], [])
  | .traced h =>
    let number := fun (s : Surf) => surfs.findIdx? (· == s)
    let own := [number h.a, number h.b].filterMap id
    -- (Where three share it, it is followed once.)
    if !((on.take 2).all own.contains) || on.length < 2 then return ([], [])
    let (ha, hb) := (h.a.held, h.b.held)
    let size := h.size.toFloat
    let all : List (Float × Surf × Float × Float × Float × Int × Float × Int) := met0.flatMap fun (_, s, m, _) =>
      ((m : Option (List Curve.At)).getD []).filterMap fun (at_ : Curve.At) => match at_ with
        | .t t =>
          let x := Surd.float t
          let (_, r, sin) := placeOn h ha hb x
          some (x, s, r, sin, arcCut h ha hb s.held x)
        | _ => none
    let kinds := s!"{h.a.kind} {h.b.kind}"
    let probe : Nat := all.foldl (init := 0) (fun n (x, s, r, sin, a, i, b, j) =>
      let v := F3.len (h.at_ x).2
      let n := dbgTrace s!"ARC at {x} of {size} r {r.log10} sin {sin} param {(max a b).log10} space {(v * max a b).log10} signs {i} {j} of {s.kind} on {kinds}" fun _ => n + 1
      all.foldl (init := n) (fun n (y, t, _, _, a', i', b', j') =>
        let d := F3.len ((placeOn h ha hb x).1 - (placeOn h ha hb y).1)
        let raw := F3.len ((h.at_ x).1 - (h.at_ y).1)
        let gap := (y - x) / (b + a')
        let more := s!"doubts {(v * b).log10} {(v * a').log10} signs {i} {j} {i'} {j'} of {s.kind} and {t.kind} at {x} {y} of {size} on {kinds}"
        if x < y && d < 1e-2 then dbgTrace s!"TWO {d.log10} gap {gap.log10} raw {raw.log10} {more}" fun _ => n + 1 else n))
    if probe > 10000000 then throw "no"
    let ts := cuts.filterMap fun | .t t => some (Surd.float t) | _ => none
    let ts := ((0 :: h.size.toFloat :: ts).toArray.qsort (· < ·)).toList
    -- (Cuts by several at one corner are one cut.)
    let one := fun (a b : Float) => b - a < 1 && F3.len ((h.at_ a).1 - (h.at_ b).1) < oneCorner
    let ts := (ts.foldl (fun acc t => match acc with
      | a :: rest => if one a t then (if t == h.size.toFloat && !rest.isEmpty then t :: rest else acc) else t :: acc
      | [] => [t]) []).reverse
    let parts ← (ts.zip (ts.drop 1)).mapM fun (a, b) => do
      let m := (a + b) / 2
      let m := if m.round > a && m.round < b then m.round else m
      -- (Where two touch all along, one place may be no telling one: then another.)
      let tell := fun (m : Float) => let (p, w) := h.at_ m; usesNear surfs rule on p (F3.unit w)
      let uses ← match tell m with
        | .ok u => pure u
        | .error why => match [0.31, 0.67, 0.13, 0.88].findSome? fun k => (tell (a + (b - a) * k)).toOption with
          | some u => pure u
          | none => throw why
      return (Curve.At.t (Surd.ofRat (floatRat a)), Curve.At.t (Surd.ofRat (floatRat b)), uses)
    let l : List Edge := (joined parts).filterMap fun (a, b, u) => if u.isEmpty then none else some ⟨g, some (a, b), u, none⟩
    return (l, l.flatMap fun e => (e.ends.map fun (a, b) => [g.point a, g.point b]).getD [])
  | .circle .. | .ellipse .. =>
    let ts := sortBy turnLt (cuts.filterMap fun | .turn c s => some (c, s) | _ => none)
    let use := fun (m : Surd × Surd) =>
      let p := Curve.At.turn m.1 m.2
      usesAt surfs rule on (g.point p) (g.way p)
    match ts with
    | [] =>
      let u ← use (1, 0)
      return (if u.isEmpty then [] else [⟨g, none, u, none⟩], [])
    | first :: rest =>
      let parts ← (ts.zip (rest ++ [first])).mapM fun (a, b) => do
        let some m := between a b | throw "no place found between two cuts of a circle"
        return (Curve.At.turn a.1 a.2, Curve.At.turn b.1 b.2, ← use m)
      match joined parts with
      | [(_, _, u)] => return (if u.isEmpty then [] else [⟨g, none, u, none⟩], [])
      | (a, b, u) :: more =>
        -- (The last goes on into the first where they are alike.)
        let parts := match more.getLast? with
          | some (c, _, v) => if u = v then (c, b, u) :: more.dropLast else (a, b, u) :: more
          | none => (a, b, u) :: more
        return (parts.filterMap fun (a, b, u) => if u.isEmpty then none else some ⟨g, some (a, b), u, none⟩, loose)
      | [] => return ([], [])

/-- The curves of two surfaces, where both their sides can matter. -/
def curvesOf (tab : List Surf) (rule : Rule) (a b : Surf × List Place) : Res (List (Curve × List Surf)) := do
  let places := (a.2.flatMap fun p => b.2.filterMap p.meet).filter fun p => !p.flat &&
    [a.1, b.1].all fun
      | .plane n d => p.opens n d
      | _ => true
  if places.isEmpty then return []
  let found := crossings a.1 b.1
  match found with
  | .ok (some l) =>
    -- (Each with the planes of the others it may cross.)
    let flats := l.map fun g => g.frame?.map fun (c, u, w) => let n := u.cross w; Surf.plane n (n.dot c)
    let all := flats.filterMap id
    -- (In one plane, circles are cut by each other's balls.)
    let rounds := l.filterMap fun | .circle c _ _ _ r2 => some (Surf.sphere c r2) | _ => none
    return (l.zip flats).map fun (g, own) => match own with
      | none => (g, [])
      | some own => (g, all.filter (fun p => (p.same own).isNone) ++
          (if all.all fun p => (p.same own).isSome then rounds.filter fun b => (g.meets b).toOption.any (·.isSome) else []))
  | _ =>
    let why := match found with
      | .error e => e
      | _ => "they cross in no line, circle or ellipse"
    let places := places.filter fun p => !p.bare
    if places.isEmpty then return []
    match places.mapM (·.box) with
    | some (box :: rest) =>
      let arcs := traced a.1 b.1 (rest.foldl Box.join box)
      return (arcs.filter fun g => (box :: rest).any fun b => (b.meet g.box).isSome).map fun g => (.traced g, [])
    | _ => throw s!"{a.1.told} and {b.1.told}: {why}"

def pairs {α : Type} : List α → List (α × α)
  | [] => []
  | x :: rest => rest.map (x, ·) ++ pairs rest

/-- A face with no edge is a whole ball or ring: one point of it tells. -/
def wholeAt (surfs : List Surf) (rule : Rule) (i : Nat) (s : Surf) : Res (Option Bool) := do
  let points ← match s with
    | .sphere c r2 => do
      -- (Round three ways, as one may lie along another surface.)
      let l ← [vec 0 0 1, vec 1 0 0, vec 2 2 1].mapM fun a => Curve.mkCircle c a r2
      pure (l.flatMap fun g => (spots 2).map fun (x, y) => g.point (.turn x y))
    | .torus c a R r => do
      let g ← Curve.mkCircle c a 1
      let k := (← rootOf "a torus's axis" (a.dot a)).inv
      pure ((spots 2 ++ spots 64).filterMap fun (x, y) =>
        let rho := R + r * x
        if rho.sign > 0 then some (c + (g.point (.turn x y) - c).smul rho + a.smul (k * r * y)) else none)
    | .egg c u v w =>
      let l : List (Rat × Rat × Rat) := [(3/5, 4/5, 0), (2/3, 2/3, 1/3), (-2/7, 3/7, 6/7), (1/9, -4/9, 8/9), (-6/11, -2/11, -9/11), (2/15, 14/15, -1/3)]
      pure (l.map fun (x, y, z) => c + u.smul (Surd.ofRat x) + v.smul (Surd.ofRat y) + w.smul (Surd.ofRat z))
    | .quad c a p q s => do
      -- (Only one closed at both ends has no edge: a spheroid, about its middle.)
      if s.sign ≥ 0 then pure [] else
        let h := -(q / (2 * s))
        let g ← Curve.mkCircle (c + a.smul h) a (p + q * h + s * h * h)
        pure ((spots 2).map fun (x, y) => g.point (.turn x y))
    | _ => pure []
  match points.findSome? fun p =>
    faceAt rule surfs.length i fun j => ((surfs[j]?).map fun t => told (t.side p)).join with
  | some f => return f
  | none => if points.isEmpty then return none else throw s!"no clear point found on a {s.kind}"

/-- Some places between two turns. -/
def between' (a b : Surd × Surd) : List (Surd × Surd) :=
  match between a b with
  | none => []
  | some m => m :: ((between a m).toList ++ (between m b).toList)

/-- The edges with each corner that is known only nearly put where others meet it: at one known
exactly if there is one there. -/
def settled (edges : List Edge) (rough : List P3) : List Edge :=
  if rough.isEmpty then edges else
    let all := edges.flatMap fun e => (e.ends.map fun (a, b) => [e.curve.point a, e.curve.point b]).getD []
    let sure := all.filter fun p => !rough.contains p
    let homes := rough.foldl (fun acc p => if acc.any (nearly p) then acc else acc ++ [p]) sure
    let home := fun p => if sure.contains p then p else (homes.find? (nearly p)).getD p
    edges.filterMap fun e => match e.ends with
      | none => some e
      | some (a, b) =>
        let p := e.curve.point a; let q := e.curve.point b
        let (p', q') := (home p, home q)
        if p == p' && q == q' then some e else some { e with tips := some (p', q') }

/-- An edge cut at those of some points that are within it. -/
def cutAt (e : Edge) (l : List P3) : List Edge :=
  let turn := fun | Curve.At.turn x y => (x, y) | .t t => (t, 0)
  let l := if e.tips.isSome then [] else l.filterMap e.curve.at?
  let inOrder := fun (a : Surd × Surd) (l : List Curve.At) =>
    sortBy (fun x y => turnLt (turnFrom a (turn x)) (turnFrom a (turn y))) l
  let cuts : List Curve.At := match e.ends, l with
    | some (.t a, .t b), l =>
      [.t a] ++ sortBy (fun x y => (turn x).1.lt (turn y).1) (l.filter fun x => a.lt (turn x).1 && (turn x).1.lt b) ++ [.t b]
    | some (a, b), l =>
      let within := fun x => x != a && x != b && turnLt (turnFrom (turn a) (turn x)) (turnFrom (turn a) (turn b))
      [a] ++ inOrder (turn a) (l.filter within) ++ [b]
    -- (A whole circle cut at one place is cut at the other end of it too.)
    | none, x :: rest =>
      let (c, s) := turn x
      let l := inOrder (c, s) (x :: rest)
      let l := if l.length = 1 then [x, .turn (-c) (-s)] else l
      l ++ l.take 1
    | none, [] => []
  if cuts.length ≤ 2 then [e] else (cuts.zip (cuts.drop 1)).map fun (a, b) => { e with ends := some (a, b) }

/-- The corners an edge runs between. -/
def _root_.LeanKernel.Edge.corners (e : Edge) : List P3 :=
  match e.tips, e.ends with
  | some (a, b), _ => [a, b]
  | _, some (a, b) => [e.curve.point a, e.curve.point b]
  | _, _ => []

/-- Edges where faces touch, each there twice, less those that part nothing: where one face is on both sides and
is still of one piece, for no way leads round along its other edges, it goes on over the line, and the two
faces beyond it meet in one edge, if they are not one that goes on as well. -/
def healed : Nat → List Edge → List Edge
  | 0, l => l
  | fuel + 1, l =>
    let isOf := fun (u v : Use) => u.surf == v.surf && u.out == v.out
    let parts := fun (e : Edge) (u : Use) =>
      let others := (l.filter fun d => d.uses.any (isOf u) && !(d.curve == e.curve && d.ends == e.ends)).map Edge.corners
      let reach := others.foldl (init := e.corners.take 1) fun got _ =>
        (others.filter (·.any got.contains)).foldl (fun got c => got ++ c.filter (!got.contains ·)) got
      (e.corners.drop 1).all reach.contains
    let twice := l.zipIdx.findSome? fun (e, i) => (l.zipIdx.drop (i + 1)).findSome? fun (d, j) =>
      if d.curve == e.curve && d.ends == e.ends then
        (e.uses.find? fun u => d.uses.contains { u with fwd := !u.fwd } && !parts e u).map (i, j, e, d, ·)
      else none
    match twice with
    | none => l
    | some (i, j, e, d, u) =>
      let left := (e.uses ++ d.uses).filter (!isOf u ·)
      let rest := (l.zipIdx.filter fun (_, k) => k != i && k != j).map (·.1)
      healed fuel (match left with | [a, b] => if isOf a b then rest else { e with uses := left } :: rest | _ => rest)

/-- The boundary of a recipe, or why this kernel does not make it. -/
def make (solid : Solid) : Res Brep := do
  let (tab, rule) := solid.number (some ⟨none, []⟩) []
  let surfs := tab.map (·.1)
  let curves := (← ((pairs tab).map fun (a, b) => Task.spawn fun _ => curvesOf surfs rule a b).mapM Task.get).flatten
  let curves := (curves.map fun g => (g.1.key, g)).foldl (init := ([] : List ((Option Arc × List Surd) × Curve × List Surf))) fun acc (k, g) =>
    if acc.any (·.1 == k) then acc.map (fun (k', h) => (k', h.1, if k' == k then h.2 ++ g.2 else h.2)) else (k, g) :: acc
  let found ← (curves.map fun (_, g, more) => Task.spawn fun _ => edgesOf tab rule g more).mapM Task.get
  let edges := settled (found.flatMap (·.1)) (found.flatMap (·.2))
  -- Where an edge of more faces than two ends on another of one of them, that one is of two bodies, or of one
  -- that meets itself there: it is cut.
  let many := (edges.filter (·.uses.length > 2)).flatMap fun f =>
    ((f.ends.map fun (a, b) => [f.curve.point a, f.curve.point b]).getD []).map (·, f.uses)
  let edges := if many.isEmpty then edges else edges.flatMap fun e =>
    cutAt e ((many.filter fun (_, l) => l.any fun u => e.uses.any fun v => u.surf == v.surf && u.out == v.out).map (·.1))
  -- (An edge that more than two faces meet along is as many as there are twos of them.)
  let edges := edges.flatMap fun e => (byTwos e.uses).map fun l => { e with uses := l }
  let edges := if many.isEmpty then edges else healed edges.length edges
  let bare := surfs.zipIdx.filter fun (_, i) => !edges.any fun e => e.uses.any (·.surf = i)
  let whole ← bare.filterMapM fun (s, i) => do return (← wholeAt surfs rule i s).map (i, ·)
  return ⟨surfs, edges, whole⟩

/-- Every edge has as many faces on its one side as on its other. -/
def closed (b : Brep) : Bool :=
  b.edges.all fun e => 2 * (e.uses.filter (·.fwd)).length = e.uses.length

end Brep
end LeanKernel
