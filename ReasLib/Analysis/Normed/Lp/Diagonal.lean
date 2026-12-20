/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Lp.lpHolder
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import ReasLib.Analysis.InnerProductSpace.L2

/-!
# Diagonal operators on ℓ²

A uniformly bounded scalar function acts on an arbitrary Hilbert sum of copies
of the field by coordinatewise multiplication. On a real sequence space,
multiplication by a real sequence defines a bounded operator
on ℓ² exactly when the sequence is bounded. The operator norm is the supremum
of the absolute diagonal entries, and the operator is self-adjoint. It is
injective exactly when every diagonal entry is nonzero, and its quadratic
form is nonnegative when all entries are nonnegative.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 2.
-/

@[expose] public section

open scoped ENNReal

namespace lp

variable {ι 𝕜 : Type*} [RCLike 𝕜] (m : ι → 𝕜) {K : ℝ}
  (hK : 0 ≤ K) (hm : ∀ i, ‖m i‖ ≤ K)

/-- The diagonal map on ℓ² with uniformly bounded entries. -/
noncomputable def diagonalCLM :
    lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ι ↦ 𝕜) 2 :=
  mapCLM 2 (fun i ↦ ContinuousLinearMap.mul 𝕜 𝕜 (m i)) hK
    (fun i ↦ (ContinuousLinearMap.opNorm_mul_apply 𝕜 𝕜 (m i)).le.trans (hm i))

@[simp] theorem diagonalCLM_apply (x : lp (fun _ : ι ↦ 𝕜) 2) (i : ι) :
    diagonalCLM m hK hm x i = m i * x i :=
  rfl

theorem norm_diagonalCLM_le : ‖diagonalCLM m hK hm‖ ≤ K :=
  norm_mapCLM_le 2 (fun i ↦ ContinuousLinearMap.mul 𝕜 𝕜 (m i)) hK
    (fun i ↦ (ContinuousLinearMap.opNorm_mul_apply 𝕜 𝕜 (m i)).le.trans (hm i))

end lp

namespace RealL2

/-- The bounded diagonal operator on real `lp (fun _ : ℕ ↦ ℝ) 2` determined by `d`. -/
noncomputable def diagonal (d : lp (fun _ : ℕ ↦ ℝ) ∞) :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  lp.diagonalCLM d (norm_nonneg d) (lp.norm_apply_le_norm ENNReal.top_ne_zero d)

/-- The diagonal operator acts by coordinatewise multiplication. -/
theorem diagonal_apply (d : lp (fun _ : ℕ ↦ ℝ) ∞) (f : lp (fun _ : ℕ ↦ ℝ) 2) (j : ℕ) :
    diagonal d f j = d j * f j := by
  rfl

/-- The diagonal operator sends a basis vector to the correspondingly scaled basis vector. -/
theorem diagonal_single (d : lp (fun _ : ℕ ↦ ℝ) ∞) (j : ℕ) (a : ℝ) :
    diagonal d (lp.single 2 j a) = lp.single 2 j (d j * a) := by
  ext k
  by_cases hk : k = j
  · subst hk
    simp [diagonal_apply]
  · simp [diagonal_apply, hk]

/-- The quadratic form of a bounded real diagonal with nonnegative coefficients is nonnegative
on every vector. -/
theorem reApplyInnerSelf_diagonal_nonneg (d : lp (fun _ : ℕ ↦ ℝ) ∞)
    (h : ∀ n, 0 ≤ d n) (f : lp (fun _ : ℕ ↦ ℝ) 2) :
    0 ≤ (diagonal d).reApplyInnerSelf f := by
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real, lp.inner_eq_tsum_mul]
  exact tsum_nonneg fun n ↦ by
    rw [diagonal_apply, mul_assoc]
    exact mul_nonneg (h n) (mul_self_nonneg (f n))

/-- The quadratic form of a bounded real diagonal at the unit coordinate vector at `n`
equals the coefficient at `n`. -/
theorem reApplyInnerSelf_diagonal_single_one (d : lp (fun _ : ℕ ↦ ℝ) ∞) (n : ℕ) :
    (diagonal d).reApplyInnerSelf (lp.single 2 n (1 : ℝ)) = d n := by
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real, lp.inner_eq_tsum_mul,
    diagonal_single, tsum_eq_single n]
  · simp
  · intro j hj
    simp [lp.single_apply, hj]

/-- A bounded diagonal operator on real `ℓ²` is injective exactly when every coefficient is
nonzero. -/
theorem diagonal_injective_iff (d : lp (fun _ : ℕ ↦ ℝ) ∞) :
    Function.Injective (diagonal d) ↔ ∀ n : ℕ, d n ≠ 0 := by
  constructor
  · intro hinj n hn
    have hzero : diagonal d (lp.single 2 n (1 : ℝ)) = diagonal d 0 := by
      simp only [diagonal_single, hn, zero_mul, lp.single_zero, map_zero]
    have hcoord := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) 2 ↦ f n) (hinj hzero)
    exact one_ne_zero (by
      simpa only [lp.single_apply_self, lp.coeFn_zero, Pi.zero_apply] using hcoord)
  · intro h f g hfg
    ext n
    have hcoord := congrArg (fun u : lp (fun _ : ℕ ↦ ℝ) 2 ↦ u n) hfg
    simp only [diagonal_apply] at hcoord
    exact mul_left_cancel₀ (h n) hcoord

/-- The canonical bounded diagonal operator attached to a coefficient sequence in `Memℓp d ∞`. -/
noncomputable def diagonalOfMem (d : ℕ → ℝ) (hd : Memℓp d ∞) :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  diagonal ⟨d, hd⟩

/-- `diagonalOfMem` acts by coordinatewise multiplication. -/
theorem diagonalOfMem_apply (d : ℕ → ℝ) (hd : Memℓp d ∞) (f : lp (fun _ : ℕ ↦ ℝ) 2) (j : ℕ) :
    diagonalOfMem d hd f j = d j * f j :=
  diagonal_apply ⟨d, hd⟩ f j

/-- A bounded coefficient sequence on real `ℓ²` defines a bounded diagonal operator. -/
theorem exists_diagonal_of_memℓp {d : ℕ → ℝ} (hd : Memℓp d ∞) :
    ∃ D : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2, ∀ f j, D f j = d j * f j := by
  exact ⟨diagonalOfMem d hd, diagonalOfMem_apply d hd⟩

/-- A coordinatewise diagonal operator on real `ℓ²` has uniformly bounded coefficients. -/
theorem memℓp_infty_of_exists_diagonal {d : ℕ → ℝ}
    (hD : ∃ D : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2, ∀ f j, D f j = d j * f j) :
    Memℓp d ∞ := by
  rw [memℓp_infty_iff]
  rcases hD with ⟨D, hD⟩
  refine ⟨‖D‖, ?_⟩
  rintro _ ⟨j, rfl⟩
  let e : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 j (1 : ℝ)
  -- Testing on a unit basis vector bounds the corresponding coefficient.
  have hp : 0 < (2 : ℝ≥0∞) := by norm_num
  have he : ‖e‖ = 1 := by
    simp only [e, lp.norm_single hp, norm_one]
  calc
    ‖d j‖ = ‖D e j‖ := by
      rw [hD e j]
      simp only [e, lp.single_apply_self, mul_one]
    _ ≤ ‖D e‖ := lp.norm_apply_le_norm hp.ne' (D e) j
    _ ≤ ‖D‖ * ‖e‖ := D.le_opNorm _
    _ = ‖D‖ := by rw [he, mul_one]

/-- A real coefficient sequence defines a continuous diagonal operator on real `ℓ²`
if and only if the sequence belongs to `ℓ∞`. -/
theorem diagonal_bounded_iff (d : ℕ → ℝ) :
    (∃ D : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2, ∀ f j, D f j = d j * f j) ↔
      Memℓp d ∞ := by
  constructor
  · exact memℓp_infty_of_exists_diagonal
  · exact exists_diagonal_of_memℓp

/-- A real coefficient sequence defines a continuous coordinatewise diagonal operator on real `ℓ²`
if and only if the absolute values of its coefficients are bounded above. -/
theorem diagonal_bounded_iff_bddAbove (d : ℕ → ℝ) :
    (∃ D : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2, ∀ f j, D f j = d j * f j) ↔
      BddAbove (Set.range fun j ↦ |d j|) := by
  rw [diagonal_bounded_iff]
  simpa only [Real.norm_eq_abs] using (memℓp_infty_iff (f := d))

/-- The norm of multiplication by one real coordinate of an `ℓ∞` sequence is bounded by
the norm of the sequence. -/
lemma mulCoordinateOpNorm_le (d : lp (fun _ : ℕ ↦ ℝ) ∞) (j : ℕ) :
    ‖ContinuousLinearMap.mul ℝ ℝ (d j)‖ ≤ ‖d‖ := by
  rw [ContinuousLinearMap.opNorm_mul_apply]
  exact lp.norm_apply_le_norm ENNReal.top_ne_zero d j

/-- The norm of each real diagonal coefficient is bounded by the operator norm. -/
private lemma coordinateNorm_le_diagonalNorm (d : lp (fun _ : ℕ ↦ ℝ) ∞) (j : ℕ) :
    ‖d j‖ ≤ ‖diagonal d‖ := by
  have hp : 0 < (2 : ℝ≥0∞) := by norm_num
  let e : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 j (1 : ℝ)
  -- The basis vector has unit norm, and the diagonal operator rescales it by the coefficient.
  have he : ‖e‖ = 1 := by
    simp only [e, lp.norm_single hp, norm_one]
  have hDe : diagonal d e = lp.single 2 j (d j) := by
    simp only [e, diagonal_single, mul_one]
  -- Compare norms using the operator norm inequality on the unit basis vector.
  have hnorm : ‖diagonal d e‖ = ‖d j‖ := by
    rw [hDe, lp.norm_single hp]
  calc
    ‖d j‖ = ‖diagonal d e‖ := hnorm.symm
    _ ≤ ‖diagonal d‖ * ‖e‖ := (diagonal d).le_opNorm e
    _ = ‖diagonal d‖ := by rw [he, mul_one]

/-- A bounded real diagonal operator on `ℓ²` is symmetric for the real inner product. -/
private lemma diagonalIsSymmetric (d : lp (fun _ : ℕ ↦ ℝ) ∞) :
    ((diagonal d : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2).IsSymmetric) := by
  intro f g
  -- Expand both inner products into coordinate sums and compare the summands pointwise.
  rw [lp.inner_eq_tsum_mul, lp.inner_eq_tsum_mul]
  refine tsum_congr fun j ↦ ?_
  simpa [diagonal_apply] using (show d j * f j * g j = f j * (d j * g j) by ring)

/-- The operator norm of a diagonal on real `ℓ²` is at most the `ℓ∞` norm of its
coefficient sequence. -/
theorem norm_diagonal_le (d : lp (fun _ : ℕ ↦ ℝ) ∞) :
    ‖diagonal d‖ ≤ ‖d‖ := by
  exact lp.norm_diagonalCLM_le d (norm_nonneg d) (lp.norm_apply_le_norm ENNReal.top_ne_zero d)

/-- The operator norm of a bounded diagonal operator on real `ℓ²` equals the `ℓ∞` norm of its
coefficient sequence. -/
theorem norm_diagonal (d : lp (fun _ : ℕ ↦ ℝ) ∞) :
    ‖diagonal d‖ = ‖d‖ := by
  apply le_antisymm
  · exact norm_diagonal_le d
  · -- Testing on each basis vector bounds every coefficient by the operator norm.
    exact lp.norm_le_of_forall_le (norm_nonneg _) (coordinateNorm_le_diagonalNorm d)

/-- The operator norm of a bounded diagonal operator on real `ℓ²` is the supremum of the
absolute values of its coefficients. -/
theorem norm_diagonal_eq_ciSup_abs (d : lp (fun _ : ℕ ↦ ℝ) ∞) :
    ‖diagonal d‖ = ⨆ j, |d j| := by
  rw [norm_diagonal]
  simpa only [Real.norm_eq_abs] using (lp.norm_eq_ciSup d)

/-- Every bounded real diagonal operator on real `ℓ²` is self-adjoint. -/
theorem isSelfAdjoint_diagonal (d : lp (fun _ : ℕ ↦ ℝ) ∞) :
    IsSelfAdjoint (diagonal d) := by
  -- Symmetry on the real inner product space is the stable route to self-adjointness.
  exact (diagonalIsSymmetric d).isSelfAdjoint

end RealL2
