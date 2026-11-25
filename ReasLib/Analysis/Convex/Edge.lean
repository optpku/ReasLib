module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

public section

universe u

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- An edge of `P` is a one-dimensional convex extreme subset of `P`. -/
structure IsEdgeOf (P F : Set E) : Prop where
  /-- The carrier of an edge is convex. -/
  convex : Convex ℝ F
  /-- The subset `F` is extreme in `P`. -/
  isExtreme : IsExtreme ℝ P F
  /-- The direction of the affine span of `F` is one-dimensional. -/
  finrank_direction_eq_one : Module.finrank ℝ (affineSpan ℝ F).direction = 1

/-- A convex extreme subset of `P` whose affine-span direction is one-dimensional
is an edge of `P`. -/
def IsEdgeOf.of_convex_isExtreme {P F : Set E}
    (hconvex : Convex ℝ F) (hextreme : IsExtreme ℝ P F)
    (hdim : Module.finrank ℝ (affineSpan ℝ F).direction = 1) : IsEdgeOf P F :=
  ⟨hconvex, hextreme, hdim⟩

/-- An edge is, in particular, an extreme subset. -/
theorem IsEdgeOf.toIsExtreme {P F : Set E} (h : IsEdgeOf P F) : IsExtreme ℝ P F :=
  h.isExtreme

/-- An edge is a convex extreme subset whose affine-span direction has dimension one. -/
theorem isEdgeOf_iff (P F : Set E) :
    IsEdgeOf P F ↔ Convex ℝ F ∧ IsExtreme ℝ P F ∧
      Module.finrank ℝ (affineSpan ℝ F).direction = 1 := by
  constructor
  · intro h
    exact ⟨h.convex, h.isExtreme, h.finrank_direction_eq_one⟩
  · rintro ⟨hconvex, hextreme, hdim⟩
    exact IsEdgeOf.of_convex_isExtreme hconvex hextreme hdim

/-- A segment with distinct endpoints is an edge of `P` exactly when it is extreme in `P`. -/
theorem IsEdgeOf.segment_iff {P : Set E} {v w : E} (hvw : v ≠ w) :
    IsEdgeOf P (segment ℝ v w) ↔ IsExtreme ℝ P (segment ℝ v w) := by
  constructor
  · intro h
    exact h.isExtreme
  · intro h
    refine ⟨convex_segment _ _, h, ?_⟩
    rw [direction_affineSpan, vectorSpan_segment]
    simpa using finrank_span_singleton (vsub_ne_zero.2 hvw.symm)

/-- The edge condition on a segment is symmetric in its endpoints. -/
theorem IsEdgeOf.segment_symm {P : Set E} {v w : E} :
    IsEdgeOf P (segment ℝ v w) ↔ IsEdgeOf P (segment ℝ w v) := by
  rw [_root_.segment_symm ℝ v w]
