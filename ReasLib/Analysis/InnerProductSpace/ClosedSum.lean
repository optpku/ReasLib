/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import ReasLib.Analysis.InnerProductSpace.Orthonormal
import ReasLib.Analysis.InnerProductSpace.RotatedClosedSpan
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Closed sums of Hilbert subspaces

In a real Hilbert space, the sum of a closed subspace with finite-dimensional
orthogonal complement and any linear subspace is closed. In particular, the sum
of two closed subspaces is closed if one of them or its orthogonal complement
is finite-dimensional.

In infinite dimension, a construction using an orthonormal sequence and rotations
through shrinking angles gives two closed subspaces intersecting only at zero
whose algebraic sum fails to be closed.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator
  Theory in Hilbert Spaces*, Chapters 2 and 3.
-/

open scoped InnerProductSpace

universe u

namespace Submodule

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- If `A` is closed, the sum `A ⊔ B` is the preimage under orthogonal projection onto
`Aᗮ` of the range of that projection restricted to `B`. -/
private lemma sup_eq_preimage_range_orthogonalProjectionOnto
    {A B : Submodule ℝ H} (hA : IsClosed (A : Set H)) :
    ((A ⊔ B : Submodule ℝ H) : Set H) =
      (let proj : H →L[ℝ] Aᗮ := Aᗮ.orthogonalProjectionOnto
       proj ⁻¹' ((proj.comp B.subtypeL).toLinearMap.range : Set Aᗮ)) := by
  let proj : H →L[ℝ] Aᗮ := Aᗮ.orthogonalProjectionOnto
  have hAA : Aᗮᗮ = A := by
    rw [A.orthogonal_orthogonal_eq_closure, hA.submodule_topologicalClosure_eq]
  ext x
  constructor
  · intro hx
    rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
    -- Projecting a vector in `A ⊔ B` forgets the `A`-component.
    refine ⟨⟨b, hb⟩, ?_⟩
    change proj b = proj (a + b)
    have hpa : proj a = 0 :=
      (orthogonalProjectionOnto_eq_zero_iff (K := Aᗮ)).mpr (hAA.symm ▸ ha)
    rw [map_add, hpa, zero_add]
  · intro hx
    rcases hx with ⟨b, hb⟩
    change proj b = proj x at hb
    -- Matching projections means the difference lies in the kernel, hence in `A`.
    have hzero : proj (x - b) = 0 := by
      rw [map_sub, hb, sub_self]
    have hxa : x - b ∈ Aᗮᗮ :=
      (orthogonalProjectionOnto_eq_zero_iff (K := Aᗮ)).mp hzero
    exact Submodule.mem_sup.mpr ⟨x - b, hAA ▸ hxa, b, b.property, sub_add_cancel x (b : H)⟩

/-- The sum `B ⊔ A` is closed for any submodule `B` when `A` is closed and its orthogonal
complement `Aᗮ` is finite-dimensional. -/
public theorem isClosed_sup_of_finiteDimensional_orthogonal_right
    {A B : Submodule ℝ H} (hA : IsClosed (A : Set H))
    [hfinite : FiniteDimensional ℝ Aᗮ] :
    IsClosed ((B ⊔ A : Submodule ℝ H) : Set H) := by
  let proj : H →L[ℝ] Aᗮ := Aᗮ.orthogonalProjectionOnto
  let f : B →ₗ[ℝ] Aᗮ := (proj.comp B.subtypeL).toLinearMap
  rw [sup_comm B A, sup_eq_preimage_range_orthogonalProjectionOnto hA]
  -- The projected range is closed because it lies in the finite-dimensional space `Aᗮ`.
  have hclosed_range : IsClosed (f.range : Set Aᗮ) :=
    Submodule.closed_of_finiteDimensional f.range
  exact hclosed_range.preimage proj.continuous

/-- The sum of two closed submodules `U` and `V` of a real Hilbert space is closed if `V`
is finite-dimensional or has finite-dimensional orthogonal complement. -/
public theorem isClosed_sup_of_finiteDimensional_or_orthogonal
    {U V : Submodule ℝ H} (hU : IsClosed (U : Set H)) (hV : IsClosed (V : Set H))
    (hfinite : FiniteDimensional ℝ V ∨ FiniteDimensional ℝ Vᗮ) :
    IsClosed ((U ⊔ V : Submodule ℝ H) : Set H) := by
  rcases hfinite with hVfinite | hVperp
  · exact isClosed_sup_finiteDimensional U V hU (ht := hVfinite)
  · exact isClosed_sup_of_finiteDimensional_orthogonal_right hV (hfinite := hVperp)

/-- An infinite-dimensional real Hilbert space contains disjoint closed linear subspaces
whose algebraic sum is not closed. -/
public theorem exists_disjoint_closed_not_isClosed_sup
    (hinfdim : ¬ FiniteDimensional ℝ H) :
    ∃ C D : Submodule ℝ H,
      IsClosed (C : Set H) ∧ IsClosed (D : Set H) ∧
      Disjoint C D ∧ ¬ IsClosed ((C ⊔ D : Submodule ℝ H) : Set H) := by
  obtain ⟨e, he⟩ := exists_orthonormal_sequence_of_not_finiteDimensional hinfdim
  -- The angles are positive and their squared sines are summable.
  let θ : ℕ → ℝ := fun n ↦ ((1 : ℝ) / 2) ^ (n + 1)
  have hθ : ∀ n : ℕ, θ n ∈ Set.Ioc (0 : ℝ) (Real.pi / 2) := by
    intro n
    constructor
    · dsimp [θ]
      positivity
    · have hθ_le_one : θ n ≤ 1 := by
        dsimp [θ]
        exact pow_le_one₀ (by norm_num) (by norm_num : ((1 : ℝ) / 2) ≤ 1)
      linarith [Real.pi_gt_three, hθ_le_one]
  have hθ_square_summable : Summable (fun n : ℕ ↦ Real.sin (θ n) ^ 2) := by
    have hθ_summable : Summable θ := by
      have hgeom :
          Summable (fun n : ℕ ↦ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n)) :=
        Summable.mul_left _ (summable_geometric_of_lt_one (by norm_num) (by norm_num))
      convert hgeom using 1
      ext n
      simp [θ, pow_succ, mul_comm]
    refine Summable.of_nonneg_of_le (fun n ↦ sq_nonneg _) ?_ hθ_summable
    intro n
    have hθ_nonneg : 0 ≤ θ n := (hθ n).1.le
    have hθ_le_one : θ n ≤ 1 := by
      dsimp [θ]
      exact pow_le_one₀ (by norm_num) (by norm_num : ((1 : ℝ) / 2) ≤ 1)
    calc
      Real.sin (θ n) ^ 2 ≤ θ n ^ 2 := Real.sin_sq_le_sq
      _ ≤ θ n := by nlinarith
  refine ⟨_root_.InnerProductSpace.evenClosedSpan e,
    _root_.InnerProductSpace.rotatedEvenOddClosedSpan e θ, ?_, ?_, ?_, ?_⟩
  · exact _root_.InnerProductSpace.isClosed_evenClosedSpan e
  · exact _root_.InnerProductSpace.isClosed_rotatedEvenOddClosedSpan e θ
  · exact _root_.InnerProductSpace.disjoint_evenClosedSpan_rotatedEvenOddClosedSpan e θ he hθ
  · exact _root_.InnerProductSpace.not_isClosed_evenClosedSpan_sup_rotatedEvenOddClosedSpan
      e θ he hθ hθ_square_summable

end Submodule
