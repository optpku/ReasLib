/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import ReasLib.Analysis.InnerProductSpace.Monotone

/-!
# Positive operators and quadratic lower bounds

A positive linear endomorphism of a real inner product space is monotone,
since its quadratic form is nonnegative. In nonzero finite dimension
its operator norm is its largest eigenvalue, obtained by maximizing the
Rayleigh quotient.

For a bounded operator, `IsStronglyPositive` expresses a uniform positive
quadratic lower bound `c * ‖x‖ ^ 2 ≤ ⟪L x, x⟫_ℝ` for all `x`.
On a real Hilbert space, `SelfAdjointStronglyPositive` combines this bound
with self-adjointness and implies positivity of the operator.

## References

* Heinz H. Bauschke and Patrick L. Combettes,
  *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 2.
-/

@[expose] public section

/-- The operator norm of a positive endomorphism of a nonzero finite-dimensional real inner
product space equals its first eigenvalue in decreasing order. -/
theorem LinearMap.IsPositive.norm_eq_eigenvalues_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {S : E →ₗ[ℝ] E} {k : ℕ} (hS : S.IsPositive)
    (hn : Module.finrank ℝ E = k) (hk : 0 < k) :
    ‖S.toContinuousLinearMap‖ = hS.isSymmetric.eigenvalues hn ⟨0, hk⟩ := by
  have hS_nonneg : ∀ x : E, 0 ≤ S.toContinuousLinearMap.rayleighQuotient x := by
    intro x
    by_cases hx : x = 0
    · simp [ContinuousLinearMap.rayleighQuotient, hx]
    · rw [ContinuousLinearMap.rayleighQuotient]
      exact div_nonneg (hS.inner_nonneg_left x) (sq_nonneg ‖x‖)
  have hbdd_all :
      BddAbove (Set.range fun x : E ↦ S.toContinuousLinearMap.rayleighQuotient x) := by
    refine ⟨‖S.toContinuousLinearMap‖, ?_⟩
    rintro y ⟨x, rfl⟩
    exact le_trans
      (by
        simpa [abs_of_nonneg (hS_nonneg x)] using
          S.toContinuousLinearMap.rayleighQuotient_le_norm x)
      le_rfl
  have hbdd_nonzero :
      BddAbove
        (Set.range fun x : {x : E // x ≠ 0} ↦ S.toContinuousLinearMap.rayleighQuotient x) :=
    hbdd_all.mono <| by
      rintro y ⟨x, rfl⟩
      exact ⟨x, rfl⟩
  have hnontrivial : Nontrivial E := Module.nontrivial_of_finrank_pos (hn ▸ hk)
  have hnonempty : Nonempty {x : E // x ≠ 0} := by
    obtain ⟨x, hx⟩ := @exists_ne E hnontrivial (0 : E)
    exact ⟨⟨x, hx⟩⟩
  have hiSup_nonzero_nonneg :
      0 ≤ ⨆ x : {x : E // x ≠ 0}, S.toContinuousLinearMap.rayleighQuotient x := by
    obtain ⟨x, hx⟩ := @exists_ne E hnontrivial (0 : E)
    exact le_trans (hS_nonneg x) (le_ciSup hbdd_nonzero ⟨x, hx⟩)
  have hsup_eq : (⨆ x : E, S.toContinuousLinearMap.rayleighQuotient x) =
      ⨆ x : {x : E // x ≠ 0}, S.toContinuousLinearMap.rayleighQuotient x := by
    apply le_antisymm
    · refine ciSup_le ?_
      intro x
      by_cases hx : x = 0
      · rw [hx, ContinuousLinearMap.rayleighQuotient_apply_zero]
        exact hiSup_nonzero_nonneg
      · exact le_ciSup hbdd_nonzero ⟨x, hx⟩
    · refine @ciSup_le ℝ {x : E // x ≠ 0} _ hnonempty _ _ ?_
      intro x
      exact le_ciSup hbdd_all x.1
  have hnorm_eq_sup :
      ‖S.toContinuousLinearMap‖ = ⨆ x : E, S.toContinuousLinearMap.rayleighQuotient x := by
    -- Positivity removes the absolute value from the Rayleigh-quotient norm formula.
    rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient _ hS.isSymmetric]
    congr with x
    exact abs_of_nonneg (hS_nonneg x)
  have hM_eig :
      Module.End.HasEigenvalue S
        (⨆ x : {x : E // x ≠ 0}, S.toContinuousLinearMap.rayleighQuotient x) := by
    -- The maximal Rayleigh quotient is itself an eigenvalue of the symmetric operator.
    simpa [ContinuousLinearMap.rayleighQuotient] using!
      (@LinearMap.IsSymmetric.hasEigenvalue_iSup_of_finiteDimensional
        ℝ _ E _ _ _ S hnontrivial hS.isSymmetric)
  obtain ⟨j, hj⟩ := hS.isSymmetric.exists_eigenvalues_eq hn hM_eig
  rw [hnorm_eq_sup, hsup_eq]
  apply le_antisymm
  · -- The decreasing spectral ordering bounds every eigenvalue by the first entry.
    rw [← hj]
    exact (hS.isSymmetric.eigenvalues_antitone hn)
      (show (⟨0, hk⟩ : Fin k) ≤ j by exact Nat.zero_le _)
  · let i0 : Fin k := ⟨0, hk⟩
    have hi0_ne : hS.isSymmetric.eigenvectorBasis hn i0 ≠ 0 := by
      intro hzero
      have hnorm : ‖hS.isSymmetric.eigenvectorBasis hn i0‖ = 1 :=
        OrthonormalBasis.norm_eq_one _ _
      simp [hzero] at hnorm
    have hray :
        S.toContinuousLinearMap.rayleighQuotient (hS.isSymmetric.eigenvectorBasis hn i0) =
          hS.isSymmetric.eigenvalues hn i0 := by
      -- Evaluate the Rayleigh quotient on a unit eigenvector for the top eigenvalue.
      rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply]
      change
        RCLike.re
            (inner ℝ (S (hS.isSymmetric.eigenvectorBasis hn i0))
              (hS.isSymmetric.eigenvectorBasis hn i0)) /
          ‖hS.isSymmetric.eigenvectorBasis hn i0‖ ^ 2 = hS.isSymmetric.eigenvalues hn i0
      rw [hS.isSymmetric.apply_eigenvectorBasis hn i0, inner_smul_left,
        OrthonormalBasis.norm_eq_one]
      simp
    rw [← hray]
    exact le_ciSup hbdd_nonzero ⟨hS.isSymmetric.eigenvectorBasis hn i0, hi0_ne⟩

/-- A positive linear operator on a real inner product space is monotone because its
diagonal inner products are nonnegative. -/
theorem LinearMap.IsPositive.isMonotone
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →ₗ[ℝ] H} (hT : T.IsPositive) : T.IsMonotone :=
  hT.inner_nonneg_left

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace ContinuousLinearMap

/-- A bounded operator `L` on a real inner product space is strongly positive if there exists
`c0 > 0` such that `c0 * ‖f‖ ^ 2 ≤ inner ℝ (L f) f` for every `f`. -/
def IsStronglyPositive (L : H →L[ℝ] H) : Prop :=
  ∃ c0 : ℝ, 0 < c0 ∧ ∀ f : H, c0 * ‖f‖ ^ 2 ≤ inner ℝ (L f) f

/-- Strong positivity of `L` is equivalent to a uniform lower bound
`c0 * ‖f‖ ^ 2 ≤ inner ℝ (L f) f` for all `f`, with `c0 > 0`. -/
theorem isStronglyPositive_iff {L : H →L[ℝ] H} :
    L.IsStronglyPositive ↔
      ∃ c0 : ℝ, 0 < c0 ∧ ∀ f : H, c0 * ‖f‖ ^ 2 ≤ inner ℝ (L f) f := by
  rfl

namespace IsStronglyPositive

/-- A strongly positive operator `L` admits a constant `c0 > 0` such that
`c0 * ‖f‖ ^ 2 ≤ inner ℝ (L f) f` for every `f`. -/
theorem exists_inner_lowerBound {L : H →L[ℝ] H} (hL : L.IsStronglyPositive) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ f : H, c0 * ‖f‖ ^ 2 ≤ inner ℝ (L f) f := by
  exact hL

/-- A strongly positive operator has strictly positive quadratic form on nonzero vectors. -/
theorem inner_pos {L : H →L[ℝ] H} (hL : L.IsStronglyPositive) {f : H} (hf : f ≠ 0) :
    0 < inner ℝ (L f) f := by
  obtain ⟨c0, hc0, hbound⟩ := hL.exists_inner_lowerBound
  have hnorm : 0 < ‖f‖ ^ 2 := by
    have hpos : 0 < ‖f‖ := norm_pos_iff.mpr hf
    positivity
  exact lt_of_lt_of_le (mul_pos hc0 hnorm) (hbound f)

end IsStronglyPositive

section

variable [CompleteSpace H]

/-- A bounded operator `L` on a real Hilbert space is self-adjoint and strongly positive
if it is self-adjoint and its quadratic form has a uniform positive lower bound
by a multiple of the squared norm. -/
structure SelfAdjointStronglyPositive (L : H →L[ℝ] H) : Prop where
  /-- The operator `L` is self-adjoint. -/
  isSelfAdjoint : IsSelfAdjoint L
  /-- The operator `L` satisfies a uniform positive quadratic lower bound on `inner ℝ (L f) f`. -/
  stronglyPositive : L.IsStronglyPositive

/-- A bounded operator on a real Hilbert space satisfies the combined predicate exactly when
it is self-adjoint and strongly positive. -/
theorem selfAdjointStronglyPositive_iff (L : H →L[ℝ] H) :
    L.SelfAdjointStronglyPositive ↔ IsSelfAdjoint L ∧ L.IsStronglyPositive :=
  ⟨fun hL => ⟨hL.isSelfAdjoint, hL.stronglyPositive⟩, fun hL => ⟨hL.1, hL.2⟩⟩

namespace SelfAdjointStronglyPositive

set_option linter.defProp false in
/-- Combine self-adjointness and strong positivity of `L` into `SelfAdjointStronglyPositive L`. -/
def ofSelfAdjoint_isStronglyPositive {L : H →L[ℝ] H}
    (hSelfAdjoint : IsSelfAdjoint L) (hStronglyPositive : L.IsStronglyPositive) :
    SelfAdjointStronglyPositive L :=
  ⟨hSelfAdjoint, hStronglyPositive⟩

/-- A self-adjoint strongly positive operator admits a constant `c0 > 0` such that
`c0 * ‖f‖ ^ 2 ≤ inner ℝ (L f) f` for every `f`. -/
theorem exists_inner_lowerBound {L : H →L[ℝ] H} (hL : SelfAdjointStronglyPositive L) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ f : H, c0 * ‖f‖ ^ 2 ≤ inner ℝ (L f) f :=
  hL.stronglyPositive.exists_inner_lowerBound

/-- A self-adjoint strongly positive operator is positive in mathlib's sense. -/
theorem isPositive {L : H →L[ℝ] H} (hL : SelfAdjointStronglyPositive L) :
    L.IsPositive := by
  rw [ContinuousLinearMap.isPositive_def']
  obtain ⟨c0, hc0, hbound⟩ := hL.exists_inner_lowerBound
  refine ⟨hL.isSelfAdjoint, fun f => ?_⟩
  have hnonneg : 0 ≤ inner ℝ (L f) f :=
    le_trans (mul_nonneg hc0.le (sq_nonneg _)) (hbound f)
  rw [ContinuousLinearMap.reApplyInnerSelf_apply]
  simpa using hnonneg

/-- A self-adjoint strongly positive operator has strictly positive quadratic form on nonzero
vectors. -/
theorem inner_pos {L : H →L[ℝ] H} (hL : SelfAdjointStronglyPositive L) {f : H} (hf : f ≠ 0) :
    0 < inner ℝ (L f) f :=
  hL.stronglyPositive.inner_pos hf

end SelfAdjointStronglyPositive

end

end ContinuousLinearMap
