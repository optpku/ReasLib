/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.ProjectionCycle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Finite-dimensional compression of strict projection cycles

The two cyclic families with `N` phases span a subspace of dimension at
most `2 * N`. A common orthogonal phase shift restricts to that span.
Orthonormal coordinates then give a Euclidean realization that preserves
strict support, a nonzero residual, and any common orthogonal phase shift.
-/

public section

namespace ConsensusADMM

universe u

variable {N : ℕ} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace ProjectionCycle

/-- A common orthogonal phase shift restricts to the joint span of the two cyclic families. -/
theorem HasOrthogonalCyclicSymmetry.on_span (η ν : ZMod N → E)
    (hsym : HasOrthogonalCyclicSymmetry η ν) :
    let S := Submodule.span ℝ (Set.range η ∪ Set.range ν)
    HasOrthogonalCyclicSymmetry
      (fun i ↦ (⟨η i, Submodule.subset_span (Set.mem_union_left _ ⟨i, rfl⟩)⟩ : S))
      (fun i ↦ (⟨ν i, Submodule.subset_span (Set.mem_union_right _ ⟨i, rfl⟩)⟩ : S)) := by
  dsimp only
  let S := Submodule.span ℝ (Set.range η ∪ Set.range ν)
  obtain ⟨U, hU⟩ := hasOrthogonalCyclicSymmetry_iff.mp hsym
  have himage : (U : E →ₗ[ℝ] E) '' (Set.range η ∪ Set.range ν) =
      Set.range η ∪ Set.range ν := by
    ext x
    constructor
    · rintro ⟨y, ⟨i, rfl⟩ | ⟨i, rfl⟩, rfl⟩
      · exact Or.inl ⟨i + 1, (hU i).1.symm⟩
      · exact Or.inr ⟨i + 1, (hU i).2.symm⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · refine ⟨η (i - 1), Or.inl ⟨i - 1, rfl⟩, ?_⟩
        change U (η (i - 1)) = η i
        simpa only [sub_add_cancel] using (hU (i - 1)).1
      · refine ⟨ν (i - 1), Or.inr ⟨i - 1, rfl⟩, ?_⟩
        change U (ν (i - 1)) = ν i
        simpa only [sub_add_cancel] using (hU (i - 1)).2
  have hspan : S.map (U : E →ₗ[ℝ] E) = S := by
    simp only [S, Submodule.map_span, himage]
  let US : S ≃ₗᵢ[ℝ] S :=
    (U.submoduleMap S).trans (LinearIsometryEquiv.ofEq _ _ hspan)
  refine ⟨US, fun i ↦ ⟨?_, ?_⟩⟩
  · exact Subtype.ext (hU i).1
  · exact Subtype.ext (hU i).2

end ProjectionCycle

namespace IsStrictProjectionCycle

open ProjectionCycle

/-- A strict cycle with a nonzero residual can be expressed in orthonormal coordinates on
its joint span, with at most two dimensions per phase. The coordinates preserve a nonzero
residual and any orthogonal cyclic symmetry. -/
theorem compress (γ : ℝ) (η ν : ZMod N → E) [NeZero N]
    (hstrict : IsStrictProjectionCycle γ η ν)
    (hnonzero : ∃ i, residual γ ν i ≠ 0) :
    ∃ d : ℕ, d ≤ 2 * N ∧
      ∃ η' ν' : ZMod N → EuclideanSpace ℝ (Fin d),
        IsStrictProjectionCycle γ η' ν' ∧ (∃ i, residual γ ν' i ≠ 0) ∧
          (HasOrthogonalCyclicSymmetry η ν → HasOrthogonalCyclicSymmetry η' ν') := by
  classical
  let S := Submodule.span ℝ (Set.range η ∪ Set.range ν)
  have hfinite : FiniteDimensional ℝ S :=
    FiniteDimensional.span_of_finite ℝ ((Set.finite_range η).union (Set.finite_range ν))
  have hrank : Module.finrank ℝ S ≤ 2 * N := by
    calc
      Module.finrank ℝ S = (Set.range (Sum.elim η ν)).finrank ℝ :=
        congrArg (fun s : Set E ↦ s.finrank ℝ) (Set.Sum.elim_range η ν).symm
      _ ≤ Fintype.card (ZMod N ⊕ ZMod N) := finrank_range_le_card (R := ℝ) (Sum.elim η ν)
      _ = 2 * N := by rw [Fintype.card_sum, ZMod.card, two_mul]
  let ηS : ZMod N → S := fun i ↦
    ⟨η i, Submodule.subset_span (Set.mem_union_left _ ⟨i, rfl⟩)⟩
  let νS : ZMod N → S := fun i ↦
    ⟨ν i, Submodule.subset_span (Set.mem_union_right _ ⟨i, rfl⟩)⟩
  let e : S ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ S)) :=
    (@stdOrthonormalBasis (𝕜 := ℝ) (E := S) _ _ _ hfinite).repr
  have hS : IsStrictProjectionCycle γ ηS νS :=
    (IsStrictProjectionCycle.map_iff S.subtypeₗᵢ γ ηS νS).mp hstrict
  refine ⟨Module.finrank ℝ S, hrank, (fun i ↦ e (ηS i)),
    (fun i ↦ e (νS i)), (IsStrictProjectionCycle.map_iff e.toLinearIsometry γ ηS νS).mpr hS,
    ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hnonzero
    refine ⟨i, fun hz ↦ hi ?_⟩
    have hcoord : residual γ (fun j ↦ e (νS j)) i = e (residual γ νS i) :=
      (cycleVectors_map e.toLinearEquiv.toLinearMap γ ηS νS i).1
    have hzS : residual γ νS i = 0 := e.injective (by rw [← hcoord, hz, map_zero])
    have hsub : residual γ ν i = S.subtypeₗᵢ (residual γ νS i) :=
      (cycleVectors_map S.subtypeₗᵢ.toLinearMap γ ηS νS i).1
    rw [hsub, hzS, map_zero]
  · intro hsym
    obtain ⟨US, hUS⟩ := HasOrthogonalCyclicSymmetry.on_span η ν hsym
    refine ⟨e.symm.trans (US.trans e), fun i ↦ ⟨?_, ?_⟩⟩
    · simpa only [LinearIsometryEquiv.trans_apply, e.symm_apply_apply] using
        congrArg e (hUS i).1
    · simpa only [LinearIsometryEquiv.trans_apply, e.symm_apply_apply] using
        congrArg e (hUS i).2

end IsStrictProjectionCycle

end ConsensusADMM
