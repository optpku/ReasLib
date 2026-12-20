/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.HeatSemigroup
public import ReasLib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Operator derivatives of spectral heat semigroups

The multiplier with symbol λᵏ exp(−λt) is bounded for every positive time.
An estimate for the scalar Taylor remainder uniform in the frequency λ
yields differentiability in operator norm, including when the generator is unbounded.
-/

public section

noncomputable section

open Filter Topology
open scoped InnerProductSpace ContDiff

namespace HilbertBasis

/-- The maximum of the symbol λᵏ exp(−λt) over nonnegative frequencies. -/
def heatPowerBound (k : ℕ) (t : ℝ) : ℝ :=
  (k / t : ℝ) ^ k * Real.exp (-(k : ℝ))

theorem heatPowerBound_nonneg (k : ℕ) {t : ℝ} (ht : 0 < t) :
    0 ≤ heatPowerBound k t := by
  unfold heatPowerBound
  positivity

theorem norm_heatPowerCoeff_le (k : ℕ) {t : ℝ} (ht : 0 < t)
    {a : ℝ} (ha : 0 ≤ a) :
    ‖a ^ k * Real.exp (-a * t)‖ ≤ heatPowerBound k t := by
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), neg_mul, mul_comm a t]
  exact Real.pow_mul_exp_neg_mul_le k ht ha

/-- A Taylor estimate with a constant independent of the nonnegative frequency. -/
theorem heatPowerCoeff_remainder_le (k : ℕ) {t h a : ℝ} (ht : 0 < t)
    (hh : |h| ≤ t / 2) (ha : 0 ≤ a) :
    |a ^ k * (Real.exp (-a * (t + h)) - Real.exp (-a * t) +
      a * h * Real.exp (-a * t))| ≤ heatPowerBound (k + 2) (t / 2) * h ^ 2 := by
  have he : Real.exp (-a * (t + h)) - Real.exp (-a * t) + a * h * Real.exp (-a * t) =
      Real.exp (-a * t) * (Real.exp (-a * h) - 1 - (-a * h)) := by
    rw [mul_add, Real.exp_add]
    ring
  rw [he, ← mul_assoc, abs_mul, abs_of_nonneg (by positivity : 0 ≤ a ^ k * Real.exp (-a * t))]
  refine (mul_le_mul_of_nonneg_left (Real.abs_exp_sub_one_sub_le_sq_mul_exp (-a * h))
    (by positivity : 0 ≤ a ^ k * Real.exp (-a * t))).trans ?_
  rw [abs_mul, abs_neg, abs_of_nonneg ha]
  calc
    _ = a ^ (k + 2) * Real.exp (-a * t + a * |h|) * h ^ 2 := by
      rw [Real.exp_add, pow_add]
      ring
    _ ≤ a ^ (k + 2) * Real.exp (-(t / 2 * a)) * h ^ 2 := by
      gcongr
      nlinarith [mul_le_mul_of_nonneg_left hh ha]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.pow_mul_exp_neg_mul_le (k + 2) (half_pos ht) ha) (sq_nonneg h)

variable {ι X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (b : HilbertBasis ι ℝ X) {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i)

/-- Apply the heat semigroup and then the indicated power of the nonnegative
generator. At nonpositive times only the zeroth power can contribute. -/
def heatPower (k : ℕ) (t : ℝ) : X →L[ℝ] X :=
  if ht : 0 < t then
    b.multiplier b (fun i ↦ lam i ^ k * Real.exp (-lam i * t)) (heatPowerBound_nonneg k ht)
      (fun i ↦ norm_heatPowerCoeff_le k ht (hlam i))
  else if k = 0 then b.heatSemigroup hlam t else 0

theorem heatPower_apply_basis (k : ℕ) {t : ℝ} (ht : 0 < t) (i : ι) :
    b.heatPower hlam k t (b i) = (lam i ^ k * Real.exp (-lam i * t)) • b i := by
  rw [heatPower, dite_eq_left ht]
  exact b.multiplier_basis b _ _ _ i

@[simp] theorem heatPower_zero (t : ℝ) : b.heatPower hlam 0 t = b.heatSemigroup hlam t := by
  by_cases ht : 0 < t
  · apply b.ext_continuousLinearMap
    intro i
    rw [b.heatPower_apply_basis hlam 0 ht, pow_zero, one_mul, b.heatSemigroup_apply_basis hlam ht.le]
  · simp [heatPower, ht]

theorem heatPower_of_nonpos {k : ℕ} (hk : k ≠ 0) {t : ℝ} (ht : t ≤ 0) :
    b.heatPower hlam k t = 0 := by
  simp [heatPower, hk, not_lt.mpr ht]

theorem hasSum_heatPower (k : ℕ) {t : ℝ} (ht : 0 < t) (v : X) :
    HasSum (fun i ↦ (lam i ^ k * Real.exp (-lam i * t)) • ⟪b i, v⟫_ℝ • b i)
      (b.heatPower hlam k t v) := by
  rw [heatPower, dite_eq_left ht]
  exact b.hasSum_multiplier b _ _ _ v

theorem heatPower_repr_apply (k : ℕ) {t : ℝ} (ht : 0 < t) (v : X) (i : ι) :
    b.repr (b.heatPower hlam k t v) i = (lam i ^ k * Real.exp (-lam i * t)) * b.repr v i := by
  rw [heatPower, dite_eq_left ht]
  exact b.repr_multiplier b _ _ _ v i

theorem heatPower_inner_apply (k : ℕ) {t : ℝ} (ht : 0 < t) (v : X) (i : ι) :
    ⟪b i, b.heatPower hlam k t v⟫_ℝ = (lam i ^ k * Real.exp (-lam i * t)) * ⟪b i, v⟫_ℝ := by
  simpa only [b.repr_apply_apply] using b.heatPower_repr_apply hlam k ht v i

theorem heatPower_isSelfAdjoint [CompleteSpace X] (k : ℕ) {t : ℝ} (ht : 0 < t) :
    IsSelfAdjoint (b.heatPower hlam k t) := by
  rw [heatPower, dite_eq_left ht]
  exact b.multiplier_isSelfAdjoint _ _ _

/-- An eigenvector of the time-one map is an eigenvector of every damped power,
even in an eigenspace of higher multiplicity. -/
theorem heatPower_apply_of_heatSemigroup_eigenvector {v : X} {a : ℝ}
    (hv : b.heatSemigroup hlam 1 v = Real.exp (-a) • v)
    (k : ℕ) {t : ℝ} (ht : 0 < t) :
    b.heatPower hlam k t v = (a ^ k * Real.exp (-a * t)) • v := by
  apply b.repr.injective
  ext i
  rw [b.heatPower_repr_apply hlam k ht, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hi : b.repr v i = 0
  · rw [hi, mul_zero, mul_zero]
  have he := b.heatSemigroup_repr_apply hlam zero_le_one v i
  rw [hv, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_one] at he
  rw [neg_injective (Real.exp_injective (mul_right_cancel₀ hi he))]

theorem heatPower_opNorm_le (k : ℕ) {t : ℝ} (ht : 0 < t) :
    ‖b.heatPower hlam k t‖ ≤ heatPowerBound k t := by
  rw [heatPower, dite_eq_left ht]
  exact b.norm_multiplier_le b _ _ _

theorem heatPower_comp_heatSemigroup (k : ℕ) {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s) :
    (b.heatPower hlam k t).comp (b.heatSemigroup hlam s) = b.heatPower hlam k (t + s) := by
  apply b.ext_continuousLinearMap
  intro i
  rw [ContinuousLinearMap.comp_apply, b.heatSemigroup_apply_basis hlam hs, map_smul,
    b.heatPower_apply_basis hlam k ht, b.heatPower_apply_basis hlam k (add_pos_of_pos_of_nonneg ht hs),
    smul_smul, mul_add, Real.exp_add, mul_comm (Real.exp _), mul_assoc]

theorem heatSemigroup_comp_heatPower (k : ℕ) {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s) :
    (b.heatSemigroup hlam s).comp (b.heatPower hlam k t) = b.heatPower hlam k (t + s) := by
  apply b.ext_continuousLinearMap
  intro i
  rw [ContinuousLinearMap.comp_apply, b.heatPower_apply_basis hlam k ht, map_smul,
    b.heatSemigroup_apply_basis hlam hs, b.heatPower_apply_basis hlam k (add_pos_of_pos_of_nonneg ht hs),
    smul_smul, mul_add, Real.exp_add, mul_assoc]

theorem norm_heatPower_remainder_le (k : ℕ) {t h : ℝ} (ht : 0 < t) (hh : |h| ≤ t / 2) :
    ‖b.heatPower hlam k (t + h) - b.heatPower hlam k t - h • -b.heatPower hlam (k + 1) t‖ ≤
      heatPowerBound (k + 2) (t / 2) * h ^ 2 := by
  have hth : 0 < t + h := by linarith [(abs_le.mp hh).1]
  refine b.opNorm_le_of_apply_basis b
    (fun i ↦ lam i ^ k * (Real.exp (-lam i * (t + h)) - Real.exp (-lam i * t) +
      lam i * h * Real.exp (-lam i * t)))
    (mul_nonneg (heatPowerBound_nonneg _ (half_pos ht)) (sq_nonneg _)) (fun i ↦ ?_) (fun i ↦ ?_)
  · rw [Real.norm_eq_abs]
    exact heatPowerCoeff_remainder_le k ht hh (hlam i)
  · rw [sub_apply, sub_apply,
      smul_apply, neg_apply,
      b.heatPower_apply_basis hlam k hth, b.heatPower_apply_basis hlam k ht,
      b.heatPower_apply_basis hlam (k + 1) ht, smul_neg, sub_neg_eq_add, smul_smul,
      ← sub_smul, ← add_smul]
    congr 1
    ring

theorem hasDerivAt_heatPower (k : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (b.heatPower hlam k) (-b.heatPower hlam (k + 1) t) t := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  let C := heatPowerBound (k + 2) (t / 2)
  have hu : Tendsto (fun h : ℝ ↦ |h|) (𝓝 0) (𝓝 0) := by simpa using
    (tendsto_id : Tendsto (fun h : ℝ ↦ h) (𝓝 0) (𝓝 0)).abs
  have hv : Tendsto (fun h : ℝ ↦ C * |h|) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using hu.const_mul C
  filter_upwards [hu.eventually (gt_mem_nhds (half_pos ht)), hv.eventually (gt_mem_nhds hε)]
    with h hh hε'
  refine (b.norm_heatPower_remainder_le hlam k ht hh.le).trans ?_
  rw [Real.norm_eq_abs, ← sq_abs, sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hε'.le (abs_nonneg _)

theorem hasDerivAt_heatSemigroup {t : ℝ} (ht : 0 < t) :
    HasDerivAt (b.heatSemigroup hlam) (-b.heatPower hlam 1 t) t := by
  simpa only [show b.heatPower hlam 0 = b.heatSemigroup hlam from
    funext (b.heatPower_zero hlam)] using b.hasDerivAt_heatPower hlam 0 ht

theorem iteratedDerivWithin_heatSemigroup_Ioi (j : ℕ) {t : ℝ} (ht : 0 < t) :
    iteratedDerivWithin j (b.heatSemigroup hlam) (Set.Ioi 0) t =
      (-1 : ℝ) ^ j • b.heatPower hlam j t := by
  induction j generalizing t with
  | zero => rw [iteratedDerivWithin_zero, pow_zero, one_smul, heatPower_zero]
  | succ j ih =>
    have he : Set.EqOn (iteratedDerivWithin j (b.heatSemigroup hlam) (Set.Ioi 0))
        ((-1 : ℝ) ^ j • b.heatPower hlam j) (Set.Ioi 0) := fun _ hs ↦ ih hs
    rw [iteratedDerivWithin_succ, derivWithin_congr he (ih ht),
      ((b.hasDerivAt_heatPower hlam j ht).const_smul ((-1 : ℝ) ^ j)).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Ioi 0 t ht), pow_succ, mul_neg_one, neg_smul, smul_neg]

theorem contDiffOn_heatPower_Ioi (k : ℕ) :
    ContDiffOn ℝ ∞ (b.heatPower hlam k) (Set.Ioi 0) := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing k with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun _ ht ↦ (b.hasDerivAt_heatPower hlam k ht).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ioi 0)]
    refine ⟨fun _ ht ↦ (b.hasDerivAt_heatPower hlam k ht).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    exact (ih (k + 1)).neg.congr fun t ht ↦
      (b.hasDerivAt_heatPower hlam k ht).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ioi 0 t ht)

theorem contDiffOn_heatSemigroup_Ioi :
    ContDiffOn ℝ ∞ (b.heatSemigroup hlam) (Set.Ioi 0) := by
  rw [← show b.heatPower hlam 0 = b.heatSemigroup hlam from funext (b.heatPower_zero hlam)]
  exact b.contDiffOn_heatPower_Ioi hlam 0

theorem heatPower_one_opNorm_le {t : ℝ} (ht : 0 < t) :
    ‖b.heatPower hlam 1 t‖ ≤ 1 / (Real.exp 1 * t) := by
  refine (b.heatPower_opNorm_le hlam 1 ht).trans_eq ?_
  rw [heatPowerBound, Nat.cast_one, pow_one, Real.exp_neg, one_div, one_div, mul_inv_rev]

/-- Uniform time regularity in operator norm, away from the initial time. -/
theorem norm_heatSemigroup_sub_le {τ u w : ℝ} (hτ : 0 < τ) (hu : τ ≤ u) (hw : τ ≤ w) :
    ‖b.heatSemigroup hlam w - b.heatSemigroup hlam u‖ ≤
      (1 / (Real.exp 1 * τ)) * |w - u| := by
  have hd (x : ℝ) (hx : x ∈ Set.Ici τ) := b.hasDerivAt_heatSemigroup hlam (hτ.trans_le hx)
  have hb (x : ℝ) (hx : x ∈ Set.Ici τ) :
      ‖deriv (b.heatSemigroup hlam) x‖ ≤ 1 / (Real.exp 1 * τ) := by
    rw [(hd x hx).deriv, norm_neg]
    exact (b.heatPower_one_opNorm_le hlam (hτ.trans_le hx)).trans
      (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le))
  rw [← Real.norm_eq_abs]
  exact Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x hx ↦ (hd x hx).differentiableAt) hb (convex_Ici τ) hu hw

/-- The differentiated spectral expansion. This series is meaningful as a
formula before assuming nonnegativity of the spectrum or positivity of time. -/
def heatDerivative (lam : ι → ℝ) (t : ℝ) (v : X) : X :=
  ∑' i, (-lam i * Real.exp (-lam i * t)) • ⟪b i, v⟫_ℝ • b i

include hlam in
theorem hasSum_heatDerivative {t : ℝ} (ht : 0 < t) (v : X) :
    HasSum (fun i ↦ (-lam i * Real.exp (-lam i * t)) • ⟪b i, v⟫_ℝ • b i)
      (-(b.heatPower hlam 1 t v)) := by
  simpa only [pow_one, neg_mul, neg_smul] using (b.hasSum_heatPower hlam 1 ht v).neg

theorem heatDerivative_eq_neg_heatPower {t : ℝ} (ht : 0 < t) (v : X) :
    b.heatDerivative lam t v = -(b.heatPower hlam 1 t v) :=
  (b.hasSum_heatDerivative hlam ht v).tsum_eq

include hlam in
theorem heatDerivative_repr_apply {t : ℝ} (ht : 0 < t) (v : X) (i : ι) :
    b.repr (b.heatDerivative lam t v) i =
      -lam i * Real.exp (-lam i * t) * b.repr v i := by
  rw [b.heatDerivative_eq_neg_heatPower hlam ht, map_neg, lp.coeFn_neg, Pi.neg_apply,
    b.heatPower_repr_apply hlam 1 ht, pow_one, neg_mul, neg_mul, neg_mul]

include hlam in
theorem norm_heatDerivative_le {t : ℝ} (ht : 0 < t) (v : X) :
    ‖b.heatDerivative lam t v‖ ≤ (1 / (Real.exp 1 * t)) * ‖v‖ := by
  rw [b.heatDerivative_eq_neg_heatPower hlam ht, norm_neg]
  exact (b.heatPower hlam 1 t).le_of_opNorm_le (b.heatPower_one_opNorm_le hlam ht) v

theorem heatDerivative_add {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s) (v : X) :
    b.heatDerivative lam (t + s) v = b.heatSemigroup hlam s (b.heatDerivative lam t v) := by
  rw [b.heatDerivative_eq_neg_heatPower hlam (add_pos_of_pos_of_nonneg ht hs),
    b.heatDerivative_eq_neg_heatPower hlam ht, ← b.heatSemigroup_comp_heatPower hlam 1 ht hs,
    ContinuousLinearMap.comp_apply, map_neg]

include hlam in
theorem heatDerivative_continuousOn (v : X) :
    ContinuousOn (fun t ↦ b.heatDerivative lam t v) (Set.Ioi 0) := by
  refine ((b.contDiffOn_heatPower_Ioi hlam 1).continuousOn.clm_apply
    (continuousOn_const (c := v))).neg.congr ?_
  exact fun _ ht ↦ b.heatDerivative_eq_neg_heatPower hlam ht v

include hlam in
theorem heatDerivative_continuousOn_uncurry :
    ContinuousOn (Function.uncurry (b.heatDerivative lam)) (Set.Ioi 0 ×ˢ Set.univ) := by
  have hc : ContinuousOn (fun p : ℝ × X ↦ b.heatPower hlam 1 p.1) (Set.Ioi 0 ×ˢ Set.univ) :=
    (b.contDiffOn_heatPower_Ioi hlam 1).continuousOn.comp continuousOn_fst (fun _ hp ↦ hp.1)
  exact (hc.clm_apply continuousOn_snd).neg.congr fun p hp ↦
    b.heatDerivative_eq_neg_heatPower hlam hp.1 p.2

theorem hasDerivAt_heatSemigroup_apply {t : ℝ} (ht : 0 < t) (v : X) :
    HasDerivAt (fun u ↦ b.heatSemigroup hlam u v) (b.heatDerivative lam t v) t := by
  rw [b.heatDerivative_eq_neg_heatPower hlam ht]
  simpa using (b.hasDerivAt_heatSemigroup hlam ht).clm_apply (hasDerivAt_const t v)

end HilbertBasis

end
