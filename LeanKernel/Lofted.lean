import LeanKernel.Edit

/-!
# Exact convex lofts

In this file we define the convex body with planar walls between two planar sections, computed exactly from its
planes. Lofts with ruled or concave walls are in `Loft.lean`.

## Main definitions

* `LeanKernel.Solid.loft`: the exact convex body between two planar sections.

## Tags

loft, convex hull, planar section
-/

namespace LeanKernel.Solid

/-- `loft a b` is the body between two planar sections, each given by its vertices in order around it. With the same
number of vertices they are joined pairwise. Otherwise each side goes to the part of the other section farthest out in
its direction: to a vertex by a triangle, or to a parallel side by a trapezoid. Joined that way they form the convex
hull of both. Every wall must be planar and none concave. `Net.loft` handles the others. -/
def loft (a b : List P3) : Res Solid := do
  let body := hull (a ++ b)
  if let .refused why := body then throw why
  let .prim faces _ := body | throw "a loft of no body"
  -- `on l` is the number of the hull's faces that all the vertices `l` lie on.
  let on := fun (l : List P3) => (faces.filter fun (s, _) => l.all fun p => s.side p = 0).length
  if on a = 0 || on b = 0 then throw "a section of a loft that is not flat, or not at its end"
  if !(sides a ++ sides b).all fun (p, q) => on [p, q] ≥ 2 then throw "a section of a loft that turns in"
  if a.length = b.length && !((sides a).zip (sides b)).all fun ((p, q), (r, s)) => on [p, q, r, s] ≥ 1 then
    throw "a wall of a loft that is not flat, or turns in"
  return body

end LeanKernel.Solid
