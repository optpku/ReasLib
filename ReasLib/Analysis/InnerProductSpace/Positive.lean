/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang, Zaiwen Wen
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import ReasLib.Analysis.InnerProductSpace.EigenvalueComparison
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

section

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {A : E →ₗ[𝕜] E}

/-- Cauchy–Schwarz for a positive operator, including a degenerate quadratic form. -/
theorem LinearMap.IsPositive.norm_inner_map_sq_le (ha : A.IsPositive) (x y : E) :
    ‖inner 𝕜 (A x) y‖ ^ 2 ≤
      RCLike.re (inner 𝕜 (A x) x) * RCLike.re (inner 𝕜 (A y) y) := by
  let b : PreInnerProductSpace.Core 𝕜 E := {
    inner := fun u v => inner 𝕜 (A u) v
    conj_inner_symm := fun u v => by rw [inner_conj_symm, ha.isSymmetric]
    re_inner_nonneg := ha.re_inner_nonneg_left
    add_left := fun _ _ _ => by rw [map_add, inner_add_left]
    smul_left := fun _ _ _ => by rw [map_smul, inner_smul_left] }
  have h := InnerProductSpace.Core.inner_mul_inner_self_le (c := b) x y
  change ‖inner 𝕜 (A x) y‖ * ‖inner 𝕜 (A y) x‖ ≤ _ at h
  rw [ha.isSymmetric y x, norm_inner_symm (𝕜 := 𝕜) y (A x), ← sq] at h
  exact h

/-- A positive operator vanishes precisely on the null space of its real
quadratic form, over either the real or the complex numbers. -/
theorem LinearMap.IsPositive.re_inner_map_self_eq_zero_iff
    (ha : A.IsPositive) {x : E} : RCLike.re (inner 𝕜 (A x) x) = 0 ↔ A x = 0 := by
  constructor
  · intro hx
    have h := ha.norm_inner_map_sq_le x (A x)
    rw [hx, zero_mul] at h
    exact inner_self_eq_zero (𝕜 := 𝕜) |>.mp
      (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))))
  · intro h
    simp [h]

/-- A symmetric form vanishing on a subspace annihilates every vector of
the subspace whose image also belongs to it. -/
theorem LinearMap.IsSymmetric.apply_eq_zero_of_mem_of_inner_eq_zero
    (ha : A.IsSymmetric) {K : Submodule 𝕜 E} {x : E} (hx : x ∈ K) (hax : A x ∈ K)
    (hz : ∀ y ∈ K, inner 𝕜 (A y) y = 0) : A x = 0 := by
  have h := hz _ (K.add_mem hx hax)
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, hz _ hx, hz _ hax,
    ha (A x) x, zero_add, add_zero, ← two_mul] at h
  exact inner_self_eq_zero (𝕜 := 𝕜) |>.mp ((mul_eq_zero.mp h).resolve_left two_ne_zero)

end

/-- The operator norm of a positive endomorphism is its largest eigenvalue. -/
theorem LinearMap.IsPositive.norm_eq_eigenvalues_zero
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] {S : E →ₗ[𝕜] E} {k : ℕ} (hS : S.IsPositive)
    (hn : Module.finrank 𝕜 E = k) (hk : 0 < k) :
    ‖S.toContinuousLinearMap‖ = hS.isSymmetric.eigenvalues hn ⟨0, hk⟩ := by
  let T := S.toContinuousLinearMap
  let i : Fin k := ⟨0, hk⟩
  rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient _ hS.isSymmetric]
  have hval (x : E) : |T.rayleighQuotient x| = RCLike.re (inner 𝕜 x (S x)) / ‖x‖ ^ 2 := by
    rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
      inner_re_symm]
    exact abs_of_nonneg (div_nonneg (hS.re_inner_nonneg_right x) (sq_nonneg _))
  refine le_antisymm (ciSup_le fun x => ?_) ?_
  · rw [hval]
    by_cases hx : x = 0
    · simpa [hx] using hS.nonneg_eigenvalues hn i
    exact (div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hx))).mpr
      (hS.isSymmetric.re_inner_apply_le_mul_norm_sq hn
        (fun j => hS.isSymmetric.eigenvalues_antitone hn (show i ≤ j from Nat.zero_le _)) x)
  · obtain ⟨x, hx, hv⟩ := hS.isSymmetric.exists_norm_eq_one_re_inner_apply_eq_eigenvalue hn i
    have h := le_ciSup T.bddAbove_rayleighQuotient x
    rwa [hval, hx, hv, one_pow, div_one] at h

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
