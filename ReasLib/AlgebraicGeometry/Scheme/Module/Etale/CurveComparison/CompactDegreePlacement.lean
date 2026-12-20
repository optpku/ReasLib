/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.CompletedTensorDerived
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Tactic

/-!
# Placing compact chains in cohomological degrees

`CompactRepresentation.curveDegreeEmbedding` sends chain degree `i` to cochain
degree `2 - i`, reversing the indexing and shifting by two. The embedding
preserves and reflects the differential relation, and sends the first three
chain degrees to cochain degrees `2`, `1`, and `0`, respectively.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CompactRepresentation

/-- Chain degree i occupies cochain degree 2-i. This is the usual negative
degree realization followed by shift [-2]; the even shift introduces no sign. -/
def curveDegreeEmbedding : (ComplexShape.down ℕ).Embedding (ComplexShape.up ℤ) :=
  ComplexShape.Embedding.mk' _ _ (fun i ↦ 2 - (i : ℤ))
    (by intro i j h; dsimp at h; omega)
    (by intro i j; change j + 1 = i ↔ (2 - (i : ℤ)) + 1 = 2 - (j : ℤ); omega)

instance : curveDegreeEmbedding.IsRelIff := by
  unfold curveDegreeEmbedding
  infer_instance

theorem curveDegree_zero : curveDegreeEmbedding.f 0 = 2 := rfl
theorem curveDegree_one : curveDegreeEmbedding.f 1 = 1 := rfl
theorem curveDegree_two : curveDegreeEmbedding.f 2 = 0 := rfl

variable (Λ G : Type u) [CommRing Λ] [Finite Λ]
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

end CompactRepresentation
