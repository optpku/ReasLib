/-
Released under Apache 2.0 license as described in the file LICENSE.
Mathematical reference: W. Sun and Y.-X. Yuan, Optimization Theory and Methods:
Nonlinear Programming, §5.1.2, (5.1.26) and Theorem 5.1.3.
-/

module

public import ReasLib.Optimization.SR1
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-!
# Stability of a finite sequence of inverse SR1 updates

Given symmetric matrices `A` and `H 0`, an update satisfying the SR1 denominator
test makes the new secant exact. Symmetry bounds the loss of accuracy on
previous secants by their previous errors and the errors in the input data.
The estimate does not involve the size of the initial matrix.

* `SR1.secantError_le` bounds the error on each actual secant.
* `SR1.basisActionError_le` passes to reference secants forming a basis.
* `SR1.inverseError_le` bounds the final operator norm error.

The estimates apply to a finite window of normalized steps. A zero step
with zero gradient difference makes a zero correction.
-/

public section

noncomputable section
namespace SR1

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "Point" => EuclideanSpace ℝ ι
local notation "Mat" => Matrix ι ι ℝ

/-- SR1 denominator test at a displacement `s` and gradient difference `y`. -/
@[expose] def PassesTest (H : Mat) (s y : Point) (r : ℝ) : Prop :=
  r * ‖y‖ * ‖residual H y s‖ ≤ |dotProduct (residual H y s) y|

private lemma symm_pair {A : Mat} (hA : A.IsSymm) (u v : Point) :
    dotProduct (Matrix.toEuclideanLin A u) v =
      dotProduct u (Matrix.toEuclideanLin A v) := by
  have e : dotProduct (Matrix.toEuclideanLin A u) v =
      dotProduct u (Matrix.toEuclideanLin A.transpose v) := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
    rw [Finset.sum_comm]
  simpa only [hA.eq] using e

private lemma exact_or_zero {H : Mat} {s y : Point} {r : ℝ} (hr : 0 < r)
    (hskip : PassesTest H s y r) (hy : y = 0 → s = 0) :
    Matrix.toEuclideanLin (update H s y) y = s := by
  by_cases h : dotProduct (residual H y s) y = 0
  · have hz : residual H y s = 0 := by
      by_cases hy0 : y = 0
      · simp [residual, hy hy0, hy0]
      by_contra hne
      have hpos := mul_pos (mul_pos hr (norm_pos_iff.mpr hy0)) (norm_pos_iff.mpr hne)
      have := hpos.trans_le hskip
      simp [h] at this
    have he : Matrix.toEuclideanLin H y = s := (sub_eq_zero.mp hz).symm
    simp [update, h, he]
  · exact update_secant H s y h

private lemma action (M : Mat) (w : Point) :
    ‖Matrix.toEuclideanLin M w‖ ≤ ‖M‖ * ‖w‖ := by
  simpa only [Matrix.l2_opNorm_toEuclideanCLM, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    using! ContinuousLinearMap.le_opNorm ((Matrix.toEuclideanCLM : Mat ≃⋆ₐ[ℝ] Point →L[ℝ] Point) M) w

omit [DecidableEq ι] in
private lemma pairing (u v : Point) : |dotProduct u v| ≤ ‖u‖ * ‖v‖ := by
  simpa [EuclideanSpace.inner_eq_star_dotProduct, Real.norm_eq_abs, dotProduct_comm,
    mul_comm] using (norm_inner_le_norm (𝕜 := ℝ) u v)

private lemma pairError {A H : Mat} (hA : A.IsSymm) (hH : H.IsSymm)
    {u v b y : Point} {δ : ℝ}
    (hu : ‖u‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hv : ‖v - Matrix.toEuclideanLin A u‖ ≤ δ)
    (hy : ‖y - Matrix.toEuclideanLin A b‖ ≤ δ) :
    |dotProduct (residual H v u) y| ≤
      2 * δ + ‖v‖ * ‖Matrix.toEuclideanLin H y - b‖ := by
  have heq :
      dotProduct (residual H v u) y =
        dotProduct u (y - Matrix.toEuclideanLin A b) +
        dotProduct (Matrix.toEuclideanLin A u - v) b +
        dotProduct v (b - Matrix.toEuclideanLin H y) := by
    simp only [residual, WithLp.ofLp_sub, sub_dotProduct, dotProduct_sub]
    rw [symm_pair hH, symm_pair hA]
    ring
  rw [heq]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
  · have h₁ := pairing u (y - Matrix.toEuclideanLin A b)
    have h₂ := pairing (Matrix.toEuclideanLin A u - v) b
    rw [norm_sub_rev (Matrix.toEuclideanLin A u)] at h₂
    have h₃ := (mul_le_mul_of_nonneg_right hu (norm_nonneg (y - Matrix.toEuclideanLin A b)))
    have h₄ := (mul_le_mul_of_nonneg_left hb (norm_nonneg (v - Matrix.toEuclideanLin A u)))
    linarith!
  · exact (pairing v (b - Matrix.toEuclideanLin H y)).trans (by rw [norm_sub_rev b])

private lemma correction {H : Mat} {u v y : Point} {r : ℝ}
    (hskip : PassesTest H u v r) :
    r * ‖v‖ * ‖Matrix.toEuclideanLin (update H u v) y - Matrix.toEuclideanLin H y‖ ≤
      |dotProduct (residual H v u) y| := by
  let z := residual H v u
  have hz :
      Matrix.toEuclideanLin (update H u v) y - Matrix.toEuclideanLin H y =
        (dotProduct z v)⁻¹ • (dotProduct z y • z) := by
    unfold update
    change Matrix.toEuclideanLin (H + (dotProduct z v)⁻¹ • Matrix.vecMulVec z z) y - _ = _
    rw [map_add, LinearMap.add_apply, add_sub_cancel_left, map_smul, LinearMap.smul_apply,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.vecMulVec_mulVec]
    ext i
    simp
  rw [hz, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv]
  change r * ‖v‖ * ‖z‖ ≤ |dotProduct z v| at hskip
  calc
    _ = (r * ‖v‖ * ‖z‖) * |dotProduct z v|⁻¹ * |dotProduct z y| := by ring
    _ ≤ (|dotProduct z v| * |dotProduct z v|⁻¹) * |dotProduct z y| := by gcongr
    _ ≤ 1 * |dotProduct z y| := by
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      by_cases h : dotProduct z v = 0
      · simp [h]
      · rw [mul_inv_cancel₀ (abs_ne_zero.mpr h)]
    _ = _ := one_mul _

/-- One update increases a previously satisfied secant error by at most
a linear function of that error and the uniform data defect. -/
theorem update_secantError_le {A H : Mat} (hA : A.IsSymm) (hH : H.IsSymm)
    {u v b y : Point} {r c δ B : ℝ} (hr : 0 < r) (hc : 0 < c) (hδ : 0 ≤ δ)
    (hB : 0 ≤ B) (hu : ‖u‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hsep : (u = 0 ∧ v = 0) ∨ c ≤ ‖v‖)
    (hv : ‖v - Matrix.toEuclideanLin A u‖ ≤ δ)
    (hy : ‖y - Matrix.toEuclideanLin A b‖ ≤ δ)
    (hskip : PassesTest H u v r)
    (hold : ‖Matrix.toEuclideanLin H y - b‖ ≤ B * δ) :
    ‖Matrix.toEuclideanLin (update H u v) y - b‖ ≤
      (B + (2 / c + B) / r) * δ := by
  have hstep : ‖Matrix.toEuclideanLin (update H u v) y - Matrix.toEuclideanLin H y‖ ≤
      (2 / c + B) / r * δ := by
    rcases hsep with ⟨rfl, rfl⟩ | hvpos
    · simp only [update, residual, map_zero, sub_self, WithLp.ofLp_zero, zero_dotProduct, inv_zero, zero_smul, add_zero, norm_zero]
      positivity
    apply le_of_mul_le_mul_left _ (mul_pos hr (hc.trans_le hvpos))
    refine (correction (y := y) hskip).trans ((pairError hA hH hu hb hv hy).trans ?_)
    have hratio : 2 ≤ ‖v‖ * (2 / c) := by
      rw [← mul_div_assoc, le_div_iff₀ hc]
      linarith
    calc
      _ ≤ ‖v‖ * (2 / c) * δ + ‖v‖ * (B * δ) := by gcongr
      _ = _ := by field_simp
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Matrix.toEuclideanLin H y) _).trans ?_
  rw [add_comm B, add_mul]
  exact add_le_add hstep hold

/-- Error factor after `k` updates with denominator threshold `r` and
nonzero secant norms bounded below by `c`. -/
def coeff (r c : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => coeff r c k + (2 / c + coeff r c k) / r

/-- The error factor is positive for positive input parameters. -/
lemma coeff_pos {r c : ℝ} (hr : 0 < r) (hc : 0 < c) (k : ℕ) :
    0 < coeff r c k := by
  induction k with
  | zero => rw [coeff]; norm_num
  | succ k ih => rw [coeff]; positivity


variable {A : Matrix ι ι ℝ} {m : ℕ} {H : ℕ → Matrix ι ι ℝ} {u v : ℕ → EuclideanSpace ℝ ι} {r c δ : ℝ}

/-- After `m` updates every input secant has error at most `coeff r c m * δ`,
where `δ` bounds all deviations of the input differences from the reference map. -/
theorem secantError_le (hA : A.IsSymm) (hr : 0 < r) (hc : 0 < c) (hδ : 0 ≤ δ)
    (hH : (H 0).IsSymm)
    (hstep : ∀ j, j < m → H (j+1) = update (H j) (u j) (v j))
    (hu : ∀ i : Fin m, ‖u i‖ ≤ 1)
    (hsep : ∀ i : Fin m, (u i = 0 ∧ v i = 0) ∨ c ≤ ‖v i‖)
    (hv : ∀ i : Fin m, ‖v i - Matrix.toEuclideanLin A (u i)‖ ≤ δ)
    (hskip : ∀ j, j < m → PassesTest (H j) (u j) (v j) r)
    (i : Fin m) :
    ‖Matrix.toEuclideanLin (H m) (v i) - u i‖ ≤ coeff r c m * δ := by
  have hsym : ∀ k ≤ m, (H k).IsSymm := by
    intro k
    induction k with
    | zero => exact fun _ ↦ hH
    | succ k ih =>
      intro hk
      rw [hstep k hk]
      exact update_isSymm (ih (by omega)) _ _
  suffices ∀ k : ℕ, i.val < k → k ≤ m →
      ‖Matrix.toEuclideanLin (H k) (v i) - u i‖ ≤ coeff r c k * δ from
    this m i.isLt le_rfl
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro hik hkm
    have hk : k < m := Nat.lt_of_succ_le hkm
    by_cases heq : i.val = k
    · subst k
      have hzero : v i = 0 → u i = 0 := by
        intro hy
        rcases hsep i with h | h
        · exact h.1
        · rw [hy, norm_zero] at h
          exact (hc.not_ge h).elim
      rw [hstep i i.isLt, exact_or_zero hr (hskip i i.isLt) hzero, sub_self, norm_zero]
      exact mul_nonneg (coeff_pos hr hc _).le hδ
    let j : Fin m := ⟨k, hk⟩
    rw [hstep k hk]
    exact update_secantError_le hA (hsym k hk.le) hr hc hδ (coeff_pos hr hc k).le
      (hu j) (hu i) (hsep j) (hv j) (hv i) (hskip k hk) (ih (by omega) (by omega))

private lemma norm_le_of_basis
    (b : Module.Basis ι ℝ Point) {M : Mat} {C η : ℝ}
    (hC : 0 ≤ C) (hη : 0 ≤ η)
    (hrepr : ∀ z : Point, ∑ a : ι, ‖b.repr z a‖ ≤ C * ‖z‖)
    (himage : ∀ a : ι, ‖Matrix.toEuclideanLin M (b a)‖ ≤ η) :
    ‖M‖ ≤ C * η := by
  let T : Point →L[ℝ] Point :=
    ((Matrix.toEuclideanCLM : Mat ≃⋆ₐ[ℝ] Point →L[ℝ] Point) M)
  have hbound :
      ∀ z : Point, ‖T z‖ ≤ (C * η) * ‖z‖ := by
    intro z
    -- Expand `z` in the chosen basis and bound the image termwise.
    calc
      ‖T z‖ = ‖T (∑ a : ι, (b.repr z a) • b a)‖ := by
            rw [b.sum_repr z]
      _ = ‖∑ a : ι, T ((b.repr z a) • b a)‖ := by
            rw [map_sum]
      _ = ‖∑ a : ι, (b.repr z a) • T (b a)‖ := by
            congr 1
            ext a
            simp
      _ ≤ ∑ a : ι, ‖(b.repr z a) • T (b a)‖ := norm_sum_le _ _
      _ = ∑ a : ι, ‖b.repr z a‖ * ‖T (b a)‖ := by
            simp [norm_smul]
      _ ≤ ∑ a : ι, ‖b.repr z a‖ * η := by
            gcongr
            have himageT : ‖T (b a)‖ ≤ η := by
              change ‖Matrix.toEuclideanLin M (b a)‖ ≤ η
              simpa [T] using himage a
            exact himageT
      _ = (∑ a : ι, ‖b.repr z a‖) * η := by
            rw [Finset.sum_mul]
      _ ≤ (C * ‖z‖) * η := by
            gcongr
            exact hrepr z
      _ = (C * η) * ‖z‖ := by ring
  have hOpNorm :
      ‖T‖ ≤ C * η := by
    exact ContinuousLinearMap.opNorm_le_bound T (by positivity) hbound
  calc
    ‖M‖ = ‖T‖ := by
          simpa [T] using (Matrix.l2_opNorm_toEuclideanCLM M).symm
    _ ≤ C * η := hOpNorm

private lemma inverse_bound {M : Mat} (hA : IsUnit A) (b : Module.Basis ι ℝ Point)
    {C η : ℝ} (hC : 0 ≤ C) (hη : 0 ≤ η)
    (hrepr : ∀ z : Point, ∑ a : ι, ‖b.repr z a‖ ≤ C * ‖z‖)
    (himage : ∀ a : ι, ‖Matrix.toEuclideanLin ((M - A⁻¹) * A) (b a)‖ ≤ η) :
    ‖M - A⁻¹‖ ≤ (C * η) * ‖A⁻¹‖ := by
  letI := hA.invertible
  calc
    ‖M - A⁻¹‖ = ‖((M - A⁻¹) * A) * A⁻¹‖ := by
      rw [mul_assoc, Matrix.mul_inv_of_invertible, mul_one]
    _ ≤ ‖(M - A⁻¹) * A‖ * ‖A⁻¹‖ := norm_mul_le _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (norm_le_of_basis b hC hη hrepr himage) (norm_nonneg _)

variable {C : ℝ} {b : Module.Basis ι ℝ (EuclideanSpace ℝ ι)} {ρ : ι → Fin m}

/-- A well-conditioned basis of selected steps controls the endpoint on
all corresponding reference secants. Only the input error must be small.
There is no smallness condition on the starting approximation. -/
theorem basisActionError_le (hA : A.IsSymm) (hAunit : IsUnit A)
    (hr : 0 < r) (hc : 0 < c) (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (hsmall : C * ‖A⁻¹‖ * δ ≤ 1 / 2)
    (hH : (H 0).IsSymm)
    (hstep : ∀ j, j < m → H (j+1) = update (H j) (u j) (v j))
    (hu : ∀ i : Fin m, ‖u i‖ ≤ 1)
    (hsep : ∀ i : Fin m, (u i = 0 ∧ v i = 0) ∨ c ≤ ‖v i‖)
    (hv : ∀ i : Fin m, ‖v i - Matrix.toEuclideanLin A (u i)‖ ≤ δ)
    (hskip : ∀ j, j < m → PassesTest (H j) (u j) (v j) r)
    (hb : ∀ a, b a = u (ρ a))
    (hrepr : ∀ z : Point, ∑ a : ι, ‖b.repr z a‖ ≤ C * ‖z‖)
    (a : ι) :
    ‖Matrix.toEuclideanLin ((H m - A⁻¹) * A) (b a)‖ ≤ 2 * (‖A⁻¹‖ + coeff r c m) * δ := by
  let B := coeff r c m
  have hB : 0 < B := coeff_pos hr hc m
  let M := H m
  have hactual (i : Fin m) : ‖Matrix.toEuclideanLin M (v i) - u i‖ ≤ B * δ :=
    secantError_le hA hr hc hδ hH hstep hu hsep hv hskip i
  letI := hAunit.invertible
  have hpert (a : ι) :
      ‖Matrix.toEuclideanLin ((M - A⁻¹) * A) (b a)‖ ≤ (‖M‖ + B) * δ := by
    let i := ρ a
    have heq : Matrix.toEuclideanLin ((M - A⁻¹) * A) (u i) =
        Matrix.toEuclideanLin M (Matrix.toEuclideanLin A (u i) - v i) +
          (Matrix.toEuclideanLin M (v i) - u i) := by
      rw [sub_mul, Matrix.inv_mul_of_invertible, map_sub, LinearMap.sub_apply, map_sub]
      have hcomp :
          Matrix.toEuclideanLin (M * A) (u i) =
            Matrix.toEuclideanLin M (Matrix.toEuclideanLin A (u i)) := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      rw [hcomp]
      have hid : Matrix.toEuclideanLin (1 : Mat) (u i) = u i := by simp
      rw [hid]
      abel
    rw [hb a, heq, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ((action M _).trans ?_) (hactual i))
    exact mul_le_mul_of_nonneg_left (by rw [norm_sub_rev]; exact hv i) (norm_nonneg _)
  have hnormM : ‖M‖ + B ≤ 2 * (‖A⁻¹‖ + B) := by
    have herr := inverse_bound hAunit b hC
      (show 0 ≤ (‖M‖ + B) * δ by positivity) hrepr hpert
    have hnorm := norm_sub_norm_le M A⁻¹
    have hmul := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ ‖M‖ + B by positivity)
    linarith
  exact (hpert a).trans (mul_le_mul_of_nonneg_right hnormM hδ)

/-- The inverse SR1 error at the end of a finite window is bounded by an
explicit multiple of the input error, uniformly over all symmetric seeds. -/
theorem inverseError_le (hA : A.IsSymm) (hAunit : IsUnit A)
    (hr : 0 < r) (hc : 0 < c) (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (hsmall : C * ‖A⁻¹‖ * δ ≤ 1 / 2)
    (hH : (H 0).IsSymm)
    (hstep : ∀ j, j < m → H (j+1) = update (H j) (u j) (v j))
    (hu : ∀ i : Fin m, ‖u i‖ ≤ 1)
    (hsep : ∀ i : Fin m, (u i = 0 ∧ v i = 0) ∨ c ≤ ‖v i‖)
    (hv : ∀ i : Fin m, ‖v i - Matrix.toEuclideanLin A (u i)‖ ≤ δ)
    (hskip : ∀ j, j < m → PassesTest (H j) (u j) (v j) r)
    (hb : ∀ a, b a = u (ρ a))
    (hrepr : ∀ z : Point, ∑ a : ι, ‖b.repr z a‖ ≤ C * ‖z‖) :
    ‖H m - A⁻¹‖ ≤ C * (2 * (‖A⁻¹‖ + coeff r c m) * δ) * ‖A⁻¹‖ := by
  exact inverse_bound hAunit b hC (by have := coeff_pos hr hc m; positivity) hrepr
    (basisActionError_le hA hAunit hr hc hδ hC hsmall hH hstep hu hsep hv hskip hb hrepr)

end SR1
