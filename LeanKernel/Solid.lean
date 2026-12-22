import LeanKernel.Curve

/-!
# Solids

In this file we define `Solid`, a solid given as a recipe: what is inside given surfaces, combined by union, difference
and intersection.

## Main definitions

* `LeanKernel.Surf.proper`: whether a surface's numbers are those of a surface of its kind, and its polynomial varies.
* `LeanKernel.Solid`: the recipe.
* `LeanKernel.Solid.holds`: whether a recipe contains a point.
* `LeanKernel.Solid.placed`: a recipe moved and scaled by a frame.
* `LeanKernel.Rule`: a recipe over numbered surfaces.
* `LeanKernel.Solid.number`: a recipe over its numbered surfaces.

## Tags

CSG, solid, union, intersection, difference
-/

namespace LeanKernel

/-! ### Proper surfaces -/

/-- `s.frame` is the point the surface `s` is placed at, and the vectors it is drawn along. A plane is placed at the
origin, along its normal. -/
def Surf.frame : Surf → P3 × List P3
  | .plane n _ => (vec 0 0 0, [n])
  | .sphere c _ => (c, [])
  | .cyl c a _ | .cone c a _ | .torus c a .. | .quad c a .. | .spun c a _ | .lathe c a .. => (c, [a])
  | .tube c u w | .trough c u w | .wall c u w _ | .plate c u w _ => (c, [u, w])
  | .horn c u w m | .egg c u w m | .husk c u w m .. | .saddle c u w m | .eave c u w m | .bead c u w m _ =>
    (c, [u, w, m])

/-- `s.varies` holds when the polynomial of the surface `s` is shown not to be constant: along some line through the
point `s` is placed at, along one of its vectors, a coordinate axis, or one of its vectors plus or minus a coordinate
axis, it is a polynomial of positive degree. Its gradient is then not zero everywhere. -/
def Surf.varies (s : Surf) : Bool :=
  let (o, l) := s.frame
  let axes := [vec 1 0 0, vec 0 1 0, vec 0 0 1]
  (l ++ axes ++ l.flatMap fun v => axes.flatMap fun e => [v + e, v - e]).any fun d => (s.onLine o d).c.length > 1

/-- `s.proper` holds when the numbers of the surface `s` are those of a surface of its kind, and its polynomial is not
constant. Its vectors are not zero and span what they are said to, the semi-axes of an ellipsoid are perpendicular, its
radii and the slope of a cone are positive, and its polynomial varies (`Surf.varies`). This does not make its zero set a
surface: that of a proper turned conic or turned cubic can still be empty, a line, or a surface its polynomial only
touches. Every surface of a solid that the kernel accepts is proper (`Solid.no`). -/
def Surf.proper (s : Surf) : Bool :=
  let pos := fun (x : Surd) => x.sign > 0
  let spans := fun (u w : P3) => !(u.cross w).isZero
  (match s with
    | .plane .. => true
    | .sphere _ r2 => pos r2
    | .cyl _ a r2 => !a.isZero && pos r2
    | .cone _ a k2 => !a.isZero && pos k2
    -- A lemon is the part of the disc across the axis, so its disc must cross it.
    | .torus _ a R r => !a.isZero && !R.isZero && pos r && (pos R || pos (r + R))
    -- Somewhere along the axis, `p + q h + s h²` is positive.
    | .quad _ a p q s => !a.isZero && (pos s || pos (q * q - 4 * p * s) || s.isZero && pos p)
    | .tube _ u w | .trough _ u w | .wall _ u w _ => spans u w
    | .horn _ u w m | .saddle _ u w m => !(u.dot (w.cross m)).isZero
    -- An ellipsoid's semi-axes are perpendicular.
    | .egg _ u v w => !(u.dot (v.cross w)).isZero && (u.dot v).isZero && (v.dot w).isZero && (w.dot u).isZero
    | .husk _ u _ w .. => !u.isZero && !w.isZero
    | .plate _ u w s => spans u w && pos s
    | .eave _ u w a | .bead _ u w a _ => spans u w && !a.isZero
    | .spun _ a _ => !a.isZero
    | .lathe _ a _ v w _ => !a.isZero && !(v.1 * w.2 - v.2 * w.1).isZero) && s.varies

inductive Solid where
  /-- The points inside every surface, or outside those marked `true`. The box contains all of it. -/
  | prim (sides : List (Surf × Bool)) (box : Option Box)
  | union (a b : Solid)
  | inter (a b : Solid)
  | diff (a b : Solid)
  /-- What was requested is not a solid, and `why` gives the reason. Nothing built from it is a solid either. -/
  | refused (why : String)
deriving Repr, Inhabited

namespace Solid

instance : Union Solid := ⟨union⟩
instance : Inter Solid := ⟨inter⟩
instance : SDiff Solid := ⟨diff⟩

/-- `s.holds p` holds when the recipe `s` contains the point `p`. -/
def holds : Solid → P3 → Bool
  | prim sides _, p => sides.all fun (s, flip) => if flip then s.side p ≥ 0 else s.side p ≤ 0
  | union a b, p => a.holds p || b.holds p
  | inter a b, p => a.holds p && b.holds p
  | diff a b, p => a.holds p && !b.holds p
  | refused _, _ => false

/-- `surfsOf s` lists the surfaces that the recipe `s` is made of. -/
def surfsOf : Solid → List Surf
  | prim sides _ => sides.map (·.1)
  | union a b | inter a b | diff a b => surfsOf a ++ surfsOf b
  | refused _ => []

/-! ### Placing -/

/-- `s.mapped f g` is the recipe `s` with each surface transformed by `f` and each box by `g`. -/
def mapped (f : Surf → Res (Surf × Bool)) (g : Box → Box) : Solid → Res Solid
  | prim sides box => do
    return prim (← sides.mapM fun (s, flip) => do let (t, turn) ← f s; return (t, flip != turn)) (box.map g)
  | union a b => do return union (← a.mapped f g) (← b.mapped f g)
  | inter a b => do return inter (← a.mapped f g) (← b.mapped f g)
  | diff a b => do return diff (← a.mapped f g) (← b.mapped f g)
  | refused why => throw why

/-- `V3.way i j k v` is `x·i + y·j + z·k`, where `v` is `(x, y, z)`. -/
def _root_.LeanKernel.V3.way {α : Type} [Arith α] (i j k v : V3 α) : V3 α := i.smul v.x + j.smul v.y + k.smul v.z

/-- `s.placed o i j k l2 l` is the surface `s` transformed by the frame at `o` of three mutually perpendicular vectors
`i`, `j` and `k` of equal length `l`, with `l2` its square. -/
def _root_.LeanKernel.Surf.placed (s : Surf) (o i j k : P3) (l2 l : Surd) : Surf :=
  let way := V3.way i j k
  let at_ := fun (p : P3) => o + way p
  match s with
  | .plane n d => let m := way n; .plane m (d * l2 + m.dot o)
  | .sphere c r2 => .sphere (at_ c) (r2 * l2)
  | .cyl c a r2 => .cyl (at_ c) (way a) (r2 * l2)
  | .cone c a k2 => .cone (at_ c) (way a) k2
  | .torus c a R r => .torus (at_ c) (way a) (R * l) (r * l)
  | .quad c a p q s => .quad (at_ c) (way a) (p * l2) (q * l2) (s * l2)
  | .tube c u w => .tube (at_ c) (way u) (way w)
  | .trough c u w => .trough (at_ c) (way u) (way w)
  | .wall c v w b => .wall (at_ c) (way v) (way w) b
  | .horn c u w m => .horn (at_ c) (way u) (way w) (way m)
  | .egg c u v w => .egg (at_ c) (way u) (way v) (way w)
  | .husk c u v w long s => .husk (at_ c) (way u) (way v) (way w) long s
  | .plate c u w s => .plate (at_ c) (way u) (way w) s
  | .eave c u w a => .eave (at_ c) (way u) (way w) (way a)
  | .bead c u w a outer => .bead (at_ c) (way u) (way w) (way a) outer
  | .spun c a q => .spun (at_ c) (way a) ⟨q.xx, q.xy * l, q.yy * l2, q.x * l, q.y * l2, q.o * l2⟩
  -- Its heights are in units of its axis, which is scaled by the same factor, so they stay as they are.
  | .lathe c a o v w b => .lathe (at_ c) (way a) (o.1 * l, o.2) (v.1 * l, v.2) (w.1 * l, w.2) b
  | .saddle c u v w => .saddle (at_ c) (way u) (way v) (way w)

/-- `s.placed o i j k` is `s` with `(x, y, z)` mapped to `o + x·i + y·j + z·k`, where `i`, `j` and `k` are of equal
length and mutually perpendicular. Their length scales the solid. -/
def placed (s : Solid) (o i j k : P3) : Res Solid := do
  let l2 := i.dot i
  if j.dot j != l2 || k.dot k != l2 || !(i.dot j).isZero || !(j.dot k).isZero || !(k.dot i).isZero then
    throw "placed by a frame that is not square"
  if l2.isZero then throw "placed by a frame of no length, which is no placement"
  let l ← rootOf "a frame's length" l2
  let box := fun (b : Box) =>
    let v := b.ivs
    let of := fun (o x y z : Surd) => Iv.ofSurd o + v.x * Iv.ofSurd x + v.y * Iv.ofSurd y + v.z * Iv.ofSurd z
    let x := of o.x i.x j.x k.x
    let y := of o.y i.y j.y k.y
    let z := of o.z i.z j.z k.z
    (⟨(x.lo, y.lo, z.lo), (x.hi, y.hi, z.hi)⟩ : Box)
  s.mapped (fun s => .ok (s.placed o i j k l2 l, false)) box

def moved (s : Solid) (o : P3) : Res Solid := s.placed o (vec 1 0 0) (vec 0 1 0) (vec 0 0 1)
def scaled (s : Solid) (k : Surd) : Res Solid := s.placed (vec 0 0 0) (vec k 0 0) (vec 0 k 0) (vec 0 0 k)

/-- `s.extent` is a box that contains `s`, where its parts give one. For a union, there is one only where both parts
have one. -/
def extent : Solid → Option Box
  | .prim _ b => b
  | .union a b => do return (← a.extent).join (← b.extent)
  | .inter a b => a.extent <|> b.extent
  | .diff a _ => a.extent
  | .refused _ => none

/-- The boxes of those of its parts that have one. They indicate the scale of the object, and may not contain it. -/
def boxes : Solid → List Box
  | .prim _ b => b.toList
  | .union a b | .inter a b | .diff a b => a.boxes ++ b.boxes
  | .refused _ => []

/-- `s.no` is the reason why `s` is not a solid, if any part of it was refused or is bounded by a surface that is not
proper (`Surf.proper`). -/
def no : Solid → Option String
  | .prim sides _ => (sides.find? fun (s, _) => !s.proper).map fun (s, _) =>
    s!"{s.told} whose numbers are not those of a surface of its kind"
  | .union a b | .inter a b | .diff a b => a.no <|> b.no
  | .refused why => some why

end Solid

/-- A recipe over numbered surfaces. `lit i flip` is inside surface `i`, or outside it. -/
inductive Rule where
  | lit (i : Nat) (flip : Bool)
  | all (l : List (Nat × Bool))
  | or (a b : Rule)
  | and (a b : Rule)
  | but (a b : Rule)
deriving Repr, Inhabited

def Rule.eval (within : Nat → Bool) : Rule → Bool
  | lit i flip => within i != flip
  | all l => l.all fun (i, flip) => within i != flip
  | or a b => a.eval within || b.eval within
  | and a b => a.eval within && b.eval within
  | but a b => a.eval within && !b.eval within

/-- The distinct surfaces of a recipe, each with the regions in which its side can matter. -/
abbrev Table := List (Surf × List Place)

/-- `t.put s at_` gives the index of the surface `s` in the table `t` and whether it faces the opposite way, with the
table extended by `s` where it is new. -/
def Table.put (s : Surf) (at_ : Option Place) : Table → Table × Nat × Bool
  | [] => ([(s.short, at_.toList)], 0, false)
  | (t, l) :: rest =>
    match t.same s with
    | some flip => ((t, l ++ at_.toList.filter (!l.contains ·)) :: rest, 0, flip)
    | none =>
      let (rest, i, flip) := put s at_ rest
      ((t, l) :: rest, i + 1, flip)

/-- A region that contains the whole recipe. -/
def Solid.place : Solid → Option Place
  | .prim sides box => (⟨none, []⟩ : Place).meet ⟨box, sides.filterMap fun (s, flip) => match s with
    | .plane n d => some (if flip then Place.half (-n) (-d) else Place.half n d)
    | _ => none⟩
  | .union a b => match a.place, b.place with
    | some ⟨some x, _⟩, some ⟨some y, _⟩ => some ⟨some (x.join y), []⟩
    | none, p => p
    | p, none => p
    | _, _ => some ⟨none, []⟩
  | .inter a b => do (← a.place).meet (← b.place)
  | .diff a _ => a.place
  | .refused _ => none

/-- `s.number limit tab` is the recipe `s` over its numbered surfaces. Outside `limit` nothing matters. A part
intersected with another matters only inside the other, and a part subtracted only inside what it is subtracted
from. -/
def Solid.number (limit : Option Place) (tab : Table) : Solid → Table × Rule
  | .prim sides box =>
    let own := do (← limit).meet (← (Solid.prim sides box).place)
    let (tab, l) := sides.foldl (fun (acc : Table × List (Nat × Bool)) (s, flip) =>
      let (tab, i, turned) := acc.1.put s own
      (tab, (i, flip != turned) :: acc.2)) (tab, [])
    (tab, .all l)
  | .union a b => let (tab, x) := a.number limit tab; let (tab, y) := b.number limit tab; (tab, .or x y)
  | .inter a b =>
    let (tab, x) := a.number (do (← limit).meet (← b.place)) tab
    let (tab, y) := b.number (do (← limit).meet (← a.place)) tab
    (tab, .and x y)
  | .diff a b =>
    let (tab, x) := a.number limit tab
    let (tab, y) := b.number (do (← limit).meet (← a.place)) tab
    (tab, .but x y)
  | .refused _ => (tab, .all [])

end LeanKernel
