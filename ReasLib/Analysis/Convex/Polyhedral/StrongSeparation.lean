/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Polyhedral.MatrixPresentation
public import ReasLib.Analysis.Convex.HyperplaneSeparation
import ReasLib.Analysis.Convex.MatrixPolyhedron.ClosedSum
import ReasLib.Analysis.Convex.Polyhedral.LinearMap

/-!
# Strong separation of polyhedra

Two nonempty disjoint polyhedra in real coordinate space admit a strongly
separating hyperplane. The result also applies to a polyhedron and a
nonempty disjoint closed convex set when every common recession direction
belongs to the lineality space of the closed convex set.

In both cases the Minkowski difference is closed and omits the origin,
which gives strong separation.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Sections 19 and 20.
-/

public section

open scoped Pointwise

/-- A polyhedron and a disjoint closed convex set can be strongly separated
if their common recession directions belong to the lineality of the latter. -/
theorem is_polyhedron.exists_stronglySeparatingHyperplane {n : ℕ} {P C : Set (Fin n → ℝ)}
    (hP : is_polyhedron P) (hp : P.Nonempty) (hc : C.Nonempty) (hC : Convex ℝ C)
    (hclosed : IsClosed C) (hd : Disjoint P C)
    (hr : recessionCone ℝ P ∩ recessionCone ℝ C ⊆ linealitySpace ℝ C) :
    ∃ H, HyperplaneSeparatesStrongly n H P C := by
  apply (exists_hyperplaneSeparatesStrongly_iff_zero_not_mem_closure_sub n P C
    hp hc hP.convex hC).mpr
  rw [(hP.isClosed_sub hC hclosed hr).closure_eq]
  rintro ⟨p, hp', c, hc', he⟩
  exact Set.disjoint_left.mp hd hp' (sub_eq_zero.mp he ▸ hc')

/-- Two nonempty disjoint polyhedral convex sets admit a strongly separating hyperplane. -/
theorem IsPolyhedralConvexSet.exists_stronglySeparatingHyperplane
    {n : ℕ} {C D : Set (Fin n → ℝ)}
    (hC : IsPolyhedralConvexSet n C) (hD : IsPolyhedralConvexSet n D)
    (hc : C.Nonempty) (hd : D.Nonempty) (hdisj : Disjoint C D) :
    ∃ H : Set (Fin n → ℝ), HyperplaneSeparatesStrongly n H C D := by
  apply (exists_hyperplaneSeparatesStrongly_iff_zero_not_mem_closure_sub n C D
    hc hd hC.convex hD.convex).2
  rw [(hC.sub hD).closed_finite_faces.1.closure_eq]
  rintro ⟨c, hc', d, hd', he⟩
  exact Set.disjoint_left.mp hdisj hc' (sub_eq_zero.mp he ▸ hd')
