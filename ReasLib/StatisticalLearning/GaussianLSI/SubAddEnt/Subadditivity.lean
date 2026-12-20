/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/
import ReasLib.MeasureTheory.Integral.CoordinateAverage
import ReasLib.StatisticalLearning.GaussianLSI.SubAddEnt.Decomposition
import ReasLib.Probability.Entropy.Duality

/-!
# Tensorization of function entropy

On a finite product of probability spaces, the entropy of a nonnegative function is
bounded by the sum of its expected single-coordinate conditional entropies. Prefix
averages and their logarithmic integrability estimates give a telescoping proof.
-/

open MeasureTheory ProbabilityTheory Real Set Filter

open scoped ENNReal NNReal BigOperators

noncomputable section

namespace SubAddEnt

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {μs : Fin n → Measure Ω} [∀ i, IsProbabilityMeasure (μs i)]

/-- If `f` is measurable and almost everywhere nonnegative and both `f` and
`f log f` are integrable, then the prefix average `T` satisfies integrability of `T log T`. -/
lemma condExpFirstK_mul_log_integrable (k : Fin (n + 1)) (f : (Fin n → Ω) → ℝ)
    (hf_meas : Measurable f)
    (hf_nn : 0 ≤ᵐ[(Measure.pi μs)] f)
    (hf_int : Integrable f (Measure.pi μs))
    (hf_log_int : Integrable (fun x => f x * log (f x)) (Measure.pi μs)) :
    Integrable (fun x => condExpFirstK (μs := μs) k f x *
                         log (condExpFirstK (μs := μs) k f x)) (Measure.pi μs) := by
  -- Define T = condExpFirstK k f for readability
  set T := condExpFirstK (μs := μs) k f
  -- Define h = condExpFirstK k (f * log f)
  set h := condExpFirstK (μs := μs) k (fun z => f z * log (f z))

  -- T is nonnegative a.e.
  have hT_nn : 0 ≤ᵐ[(Measure.pi μs)] T := condExpFirstK_nonneg_ae k f hf_nn

  -- h is integrable (by condExpFirstK_integrable)
  have hh_int : Integrable h (Measure.pi μs) := condExpFirstK_integrable k (fun z => f z * log (f z)) hf_log_int

  -- T is measurable
  have hT_meas : Measurable T := condExpFirstK_measurable k f hf_meas

  -- By Jensen's inequality: T * log T ≤ h a.e.
  -- This follows from the convexity of t * log t
  have h_jensen : ∀ᵐ x ∂(Measure.pi μs), T x * log (T x) ≤ h x := by
    -- The substitution map φ : (Measure.pi μs) × (Measure.pi μs) → (Measure.pi μs) that selects coords based on k
    set φ := fun (p : (Fin n → Ω) × (Fin n → Ω)) =>
      (fun j : Fin n => if j.val < k.val then p.1 j else p.2 j) with hφ_def
    have hφ_mp : MeasurePreserving φ ((Measure.pi μs).prod (Measure.pi μs)) (Measure.pi μs) :=
      measurePreserving_pi_select μs (fun j => j.val < k.val)
    -- f ∘ φ satisfies the nonnegativity condition a.e.
    have hfφ_nn : 0 ≤ᵐ[(Measure.pi μs).prod (Measure.pi μs)] (f ∘ φ) := hφ_mp.quasiMeasurePreserving.ae hf_nn
    have hfφ_ae_ae : ∀ᵐ x ∂(Measure.pi μs), ∀ᵐ y ∂(Measure.pi μs), 0 ≤ f (φ (x, y)) := Measure.ae_ae_of_ae_prod hfφ_nn
    -- f ∘ φ is integrable
    have hfφ_int : Integrable (f ∘ φ) ((Measure.pi μs).prod (Measure.pi μs)) := hφ_mp.integrable_comp_of_integrable hf_int
    have hint_ae : ∀ᵐ x ∂(Measure.pi μs), Integrable (fun y => f (φ (x, y))) (Measure.pi μs) := hfφ_int.prod_right_ae
    -- f * log f ∘ φ is integrable
    have hflogφ_int : Integrable ((fun z => f z * log (f z)) ∘ φ) ((Measure.pi μs).prod (Measure.pi μs)) :=
      hφ_mp.integrable_comp_of_integrable hf_log_int
    have hlogint_ae : ∀ᵐ x ∂(Measure.pi μs), Integrable (fun y => f (φ (x, y)) * log (f (φ (x, y)))) (Measure.pi μs) :=
      hflogφ_int.prod_right_ae
    -- Apply Jensen's inequality slicewise
    filter_upwards [hfφ_ae_ae, hint_ae, hlogint_ae] with x hnn hint hlogint
    -- At this point, we need Jensen for the conditional expectation
    have hφ_convex : ConvexOn ℝ (Ici 0) (fun t => t * log t) := Real.convexOn_mul_log
    have hcont : ContinuousOn (fun t => t * log t) (Ici 0) := Real.continuous_mul_log.continuousOn
    have hclosed : IsClosed (Ici (0 : ℝ)) := isClosed_Ici
    -- The slice function
    set g := fun y => f (φ (x, y))
    have hmem : ∀ᵐ y ∂(Measure.pi μs), g y ∈ Ici (0 : ℝ) := hnn
    -- T x = ∫ g d(Measure.pi μs)
    have hT_eq : T x = ∫ y, g y ∂(Measure.pi μs) := by
      simp only [T, condExpFirstK, hφ_def, g]
    -- h x = ∫ g * log g d(Measure.pi μs)
    have hh_eq : h x = ∫ y, g y * log (g y) ∂(Measure.pi μs) := by
      simp only [h, condExpFirstK, hφ_def, g]
    rw [hT_eq, hh_eq]
    exact hφ_convex.map_integral_le hcont hclosed hmem hint hlogint

  -- The bounding function: |h| + 1
  have hbound_int : Integrable (fun x => |h x| + 1) (Measure.pi μs) := hh_int.abs.add (integrable_const 1)

  -- T * log T is AEStronglyMeasurable
  have hTlog_aesm : AEStronglyMeasurable (fun x => T x * log (T x)) (Measure.pi μs) :=
    (hT_meas.mul (measurable_log.comp hT_meas)).aestronglyMeasurable

  apply Integrable.mono' hbound_int hTlog_aesm
  -- The bound: ‖T * log T‖ ≤ |h| + 1
  filter_upwards [hT_nn, h_jensen] with x hT_x_nn hj_x
  rw [Real.norm_eq_abs]
  -- Need: |T x * log (T x)| ≤ |h x| + 1
  by_cases hTx_le_one : T x ≤ 1
  · -- Case: T x ≤ 1
    by_cases hTx_pos : 0 < T x
    · -- 0 < T x ≤ 1: use |x log x| < 1
      have hbound : |T x * log (T x)| < 1 := by
        rw [mul_comm]
        exact Real.abs_log_mul_self_lt (T x) hTx_pos hTx_le_one
      linarith [abs_nonneg (h x)]
    · -- T x = 0 (since T x ≥ 0 and ¬(0 < T x))
      push Not at hTx_pos
      have hTx_zero : T x = 0 := le_antisymm hTx_pos hT_x_nn
      simp only [hTx_zero, zero_mul, abs_zero]
      linarith [abs_nonneg (h x)]
  · -- Case: T x > 1: T * log T ≥ 0 and T * log T ≤ h, so |T * log T| ≤ |h|
    push Not at hTx_le_one
    have hTlog_nn : 0 ≤ T x * log (T x) := Real.mul_log_nonneg (le_of_lt hTx_le_one)
    have : |T x * log (T x)| = T x * log (T x) := abs_of_nonneg hTlog_nn
    rw [this]
    calc T x * log (T x) ≤ h x := hj_x
      _ ≤ |h x| := le_abs_self _
      _ ≤ |h x| + 1 := by linarith

/-- If `f` is measurable and almost everywhere nonnegative and both `f` and
`f log f` are integrable, then `f log T` is integrable for its prefix average `T`. -/
lemma f_mul_log_condExpFirstK_integrable (k : Fin (n + 1)) (f : (Fin n → Ω) → ℝ)
    (hf_meas : Measurable f)
    (hf_nn : 0 ≤ᵐ[(Measure.pi μs)] f)
    (hf_int : Integrable f (Measure.pi μs))
    (hf_log_int : Integrable (fun x => f x * log (f x)) (Measure.pi μs)) :
    Integrable (fun x => f x * log (condExpFirstK (μs := μs) k f x)) (Measure.pi μs) := by
  -- Define T = condExpFirstK k f for readability
  set T := condExpFirstK (μs := μs) k f
  -- T is nonnegative a.e.
  have hT_nn : 0 ≤ᵐ[(Measure.pi μs)] T := condExpFirstK_nonneg_ae k f hf_nn
  -- T is measurable
  have hT_meas : Measurable T := condExpFirstK_measurable k f hf_meas
  -- T * log T is integrable
  have hTlogT_int : Integrable (fun x => T x * log (T x)) (Measure.pi μs) :=
    condExpFirstK_mul_log_integrable k f hf_meas hf_nn hf_int hf_log_int

  -- The substitution map φ : (Measure.pi μs) × (Measure.pi μs) → (Measure.pi μs) that selects coords based on k
  set φ := fun (p : (Fin n → Ω) × (Fin n → Ω)) =>
    (fun j : Fin n => if j.val < k.val then p.1 j else p.2 j) with hφ_def
  have hφ_mp : MeasurePreserving φ ((Measure.pi μs).prod (Measure.pi μs)) (Measure.pi μs) :=
    measurePreserving_pi_select μs (fun j => j.val < k.val)
  have hφ_meas : Measurable φ := hφ_mp.measurable

  -- Key observation: T(φ(x, y)) = T(x) because T only depends on the first k coordinates
  have hT_first_k : ∀ x y, T (φ (x, y)) = T x := by
    intro x y
    simp only [T, condExpFirstK, hφ_def]
    congr 1 with w
    congr 1 with j
    by_cases hj : j.val < k.val
    · simp only [hj, ↓reduceIte]
    · simp only [hj, ↓reduceIte]

  -- f ∘ φ is integrable
  have hfφ_int : Integrable (f ∘ φ) ((Measure.pi μs).prod (Measure.pi μs)) := hφ_mp.integrable_comp_of_integrable hf_int

  -- The product function (x, y) ↦ f(φ(x,y)) * log(T(x)) is integrable
  have hprod_int : Integrable (fun p : (Fin n → Ω) × (Fin n → Ω) => f (φ p) * log (T p.1)) ((Measure.pi μs).prod (Measure.pi μs)) := by

    -- Use Fubini for integrability
    have hprod_aesm : AEStronglyMeasurable (fun p => f (φ p) * log (T p.1)) ((Measure.pi μs).prod (Measure.pi μs)) := by
      apply AEStronglyMeasurable.mul
      · exact (hf_meas.comp hφ_meas).aestronglyMeasurable
      · exact (measurable_log.comp (hT_meas.comp measurable_fst)).aestronglyMeasurable

    have hfφ_nn : 0 ≤ᵐ[(Measure.pi μs).prod (Measure.pi μs)] (f ∘ φ) := hφ_mp.quasiMeasurePreserving.ae hf_nn
    have hfφ_ae_ae : ∀ᵐ x ∂(Measure.pi μs), ∀ᵐ y ∂(Measure.pi μs), 0 ≤ f (φ (x, y)) := Measure.ae_ae_of_ae_prod hfφ_nn
    have hint_ae : ∀ᵐ x ∂(Measure.pi μs), Integrable (fun y => f (φ (x, y))) (Measure.pi μs) := hfφ_int.prod_right_ae

    -- For a.e. x, the inner integral ∫ |f(φ(x,y)) * log(T(x))| d(Measure.pi μs)(y) = |log(T(x))| * T(x)
    have h_inner : ∀ᵐ x ∂(Measure.pi μs), ∫ y, ‖f (φ (x, y)) * log (T x)‖ ∂(Measure.pi μs) = ‖T x * log (T x)‖ := by
      filter_upwards [hfφ_ae_ae, hint_ae, hT_nn] with x hnn hint hT_x_nn
      have h1 : ∫ y, ‖f (φ (x, y)) * log (T x)‖ ∂(Measure.pi μs) = ∫ y, ‖f (φ (x, y))‖ * ‖log (T x)‖ ∂(Measure.pi μs) := by
        apply integral_congr_ae
        filter_upwards with y
        rw [norm_mul]
      rw [h1]
      have h2 : ∫ y, ‖f (φ (x, y))‖ * ‖log (T x)‖ ∂(Measure.pi μs) = ‖log (T x)‖ * ∫ y, ‖f (φ (x, y))‖ ∂(Measure.pi μs) := by
        have heq : ∀ y, ‖f (φ (x, y))‖ * ‖log (T x)‖ = ‖log (T x)‖ * ‖f (φ (x, y))‖ := fun y => mul_comm _ _
        simp_rw [heq]
        exact integral_const_mul _ _
      rw [h2]
      -- ∫ ‖f(φ(x,y))‖ d(Measure.pi μs) = ∫ f(φ(x,y)) d(Measure.pi μs) = T(x) when f ≥ 0 a.e.
      have h3 : ∫ y, ‖f (φ (x, y))‖ ∂(Measure.pi μs) = ∫ y, f (φ (x, y)) ∂(Measure.pi μs) := by
        apply integral_congr_ae
        filter_upwards [hnn] with y hy
        rw [Real.norm_eq_abs, abs_of_nonneg hy]
      rw [h3]
      -- ∫ f(φ(x,y)) d(Measure.pi μs) = T(x)
      have h4 : ∫ y, f (φ (x, y)) ∂(Measure.pi μs) = T x := by
        simp only [T, condExpFirstK, hφ_def]
      rw [h4]
      -- |log(T x)| * T x = |T x * log(T x)| when T x ≥ 0
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases hTx_zero : T x = 0
      · simp [hTx_zero]
      · have hTx_pos : 0 < T x := lt_of_le_of_ne hT_x_nn (Ne.symm hTx_zero)
        rw [abs_mul, abs_of_nonneg (le_of_lt hTx_pos), mul_comm]

    -- Now use Fubini: if iterated integral is finite, then the product is integrable
    rw [Integrable, and_iff_right hprod_aesm]
    calc ∫⁻ p, ‖f (φ p) * log (T p.1)‖₊ ∂((Measure.pi μs).prod (Measure.pi μs))
        = ∫⁻ x, ∫⁻ y, ‖f (φ (x, y)) * log (T x)‖₊ ∂(Measure.pi μs) ∂(Measure.pi μs) := by
            rw [MeasureTheory.lintegral_prod _ hprod_aesm.aemeasurable.nnnorm.coe_nnreal_ennreal]
      _ = ∫⁻ x, ENNReal.ofReal (∫ y, ‖f (φ (x, y)) * log (T x)‖ ∂(Measure.pi μs)) ∂(Measure.pi μs) := by
            apply lintegral_congr_ae
            filter_upwards [hint_ae] with x hint
            -- Convert nnnorm to ofReal norm
            have hnorm_eq : ∀ y, (‖f (φ (x, y)) * log (T x)‖₊ : ℝ≥0∞) =
                ENNReal.ofReal ‖f (φ (x, y)) * log (T x)‖ := fun y => by
              rw [← enorm_eq_nnnorm, ← ofReal_norm]
            simp_rw [hnorm_eq]
            rw [ofReal_integral_eq_lintegral_ofReal]
            · -- Integrability of the norm function
              have heq : (fun y => ‖f (φ (x, y)) * log (T x)‖) = (fun y => ‖f (φ (x, y))‖ * ‖log (T x)‖) := by
                ext y; exact norm_mul _ _
              rw [heq]
              exact hint.norm.mul_const _
            · filter_upwards with y; exact norm_nonneg _
      _ = ∫⁻ x, ENNReal.ofReal ‖T x * log (T x)‖ ∂(Measure.pi μs) := by
            apply lintegral_congr_ae
            filter_upwards [h_inner] with x hx
            rw [hx]
      _ = ∫⁻ x, ‖T x * log (T x)‖₊ ∂(Measure.pi μs) := by
            apply lintegral_congr_ae
            filter_upwards with x
            rw [ofReal_norm, enorm_eq_nnnorm]
      _ < ⊤ := hTlogT_int.2

  -- Show that the function is dominated by something integrable
  have hflogT_aesm : AEStronglyMeasurable (fun x => f x * log (T x)) (Measure.pi μs) :=
    (hf_meas.mul (measurable_log.comp hT_meas)).aestronglyMeasurable

  -- Use Fubini characterization: the integral ∫ |f * log T| d(Measure.pi μs) = ∫ |T * log T| d(Measure.pi μs)
  rw [Integrable, and_iff_right hflogT_aesm]

  -- Show ∫⁻ |f * log T| d(Measure.pi μs) = ∫⁻ |T * log T| d(Measure.pi μs) via measure-preserving map
  -- Key: T(φ(p)) = T(p.1) by hT_first_k, so f(φ(p)) * log(T(φ(p))) = f(φ(p)) * log(T(p.1))
  have h_eq_integrand : ∀ p : (Fin n → Ω) × (Fin n → Ω),
      ‖f (φ p) * log (T (φ p))‖₊ = ‖f (φ p) * log (T p.1)‖₊ := by
    intro p
    rw [hT_first_k p.1 p.2]
  calc ∫⁻ x, ‖f x * log (T x)‖₊ ∂(Measure.pi μs)
      = ∫⁻ p, ‖f (φ p) * log (T (φ p))‖₊ ∂((Measure.pi μs).prod (Measure.pi μs)) := by
          rw [← hφ_mp.lintegral_comp]
          exact (hf_meas.mul (measurable_log.comp hT_meas)).nnnorm.coe_nnreal_ennreal
    _ = ∫⁻ p, ‖f (φ p) * log (T p.1)‖₊ ∂((Measure.pi μs).prod (Measure.pi μs)) := by
          apply lintegral_congr
          intro p
          rw [h_eq_integrand p]
    _ < ⊤ := hprod_int.2

/-- For measurable, almost everywhere nonnegative `f` with `f` and `f log f`
integrable, the product of `f` with the logarithm of the coordinate-`i` average of
its prefix average at `i.succ` is integrable. -/
private lemma f_mul_log_condExpExceptCoord_condExpFirstK_integrable (i : Fin n) (f : (Fin n → Ω) → ℝ)
    (hf_meas : Measurable f) (hf_nn : 0 ≤ᵐ[(Measure.pi μs)] f) (hf_int : Integrable f (Measure.pi μs))
    (hf_log_int : Integrable (fun x => f x * log (f x)) (Measure.pi μs)) :
    Integrable (fun x => f x *
        log (condExpExceptCoord (μs := μs) i (condExpFirstK (μs := μs) i.succ f) x)) (Measure.pi μs) := by
  -- By tower property: condExpFirstK i.castSucc f =ᵐ condExpExceptCoord i (condExpFirstK i.succ f)
  have h_tower := condExpFirstK_tower i f hf_meas hf_nn hf_int

  -- The target function is a.e. equal to f * log(condExpFirstK i.castSucc f)
  have h_ae_eq : (fun x => f x * log (condExpFirstK (μs := μs) i.castSucc f x)) =ᵐ[(Measure.pi μs)]
      (fun x => f x *
      log (condExpExceptCoord (μs := μs) i (condExpFirstK (μs := μs) i.succ f) x)) := by
    filter_upwards [h_tower] with x hx
    rw [hx]

  -- Apply integrability for f * log(condExpFirstK i.castSucc f)
  have hint := f_mul_log_condExpFirstK_integrable i.castSucc f hf_meas hf_nn hf_int hf_log_int
  exact hint.congr h_ae_eq

/-- For measurable, almost everywhere nonnegative `f` with `f` and `f log f`
integrable, the coordinate-`i` average of `f` times the logarithm of the coordinate-`i`
average of its prefix average at `i.succ` is integrable. -/
private lemma condExpExceptCoord_mul_log_condExpFirstK_integrable (i : Fin n) (f : (Fin n → Ω) → ℝ)
    (hf_meas : Measurable f) (hf_nn : 0 ≤ᵐ[(Measure.pi μs)] f) (hf_int : Integrable f (Measure.pi μs))
    (hf_log_int : Integrable (fun x => f x * log (f x)) (Measure.pi μs)) :
    Integrable (fun x => condExpExceptCoord (μs := μs) i f x *
        log (condExpExceptCoord (μs := μs) i (condExpFirstK (μs := μs) i.succ f) x)) (Measure.pi μs) := by
  -- By tower property: E^{(i)}[T_{i+1}] = T_i a.e.
  have h_tower := condExpFirstK_tower i f hf_meas hf_nn hf_int

  -- So the target is a.e. equal to E^{(i)}[f] * log(T_i)
  set T_i := condExpFirstK (μs := μs) i.castSucc f
  set E_i_f := condExpExceptCoord (μs := μs) i f

  have h_target_ae : (fun x => E_i_f x *
      log (condExpExceptCoord (μs := μs) i (condExpFirstK (μs := μs) i.succ f) x)) =ᵐ[(Measure.pi μs)]
      (fun x => E_i_f x * log (T_i x)) := by
    filter_upwards [h_tower] with x hx
    rw [hx]

  -- T_i is measurable
  have hT_meas : Measurable T_i := condExpFirstK_measurable i.castSucc f hf_meas
  -- E^{(i)}[f] is integrable (hence AEStronglyMeasurable)
  have hE_int := condExpExceptCoord_integrable i f hf_int

  have hE_aesm : AEStronglyMeasurable E_i_f (Measure.pi μs) := hE_int.aestronglyMeasurable
  have hlogT_aesm : AEStronglyMeasurable (fun x => log (T_i x)) (Measure.pi μs) :=
    (measurable_log.comp hT_meas).aestronglyMeasurable
  have hprod_aesm : AEStronglyMeasurable (fun x => E_i_f x * log (T_i x)) (Measure.pi μs) :=
    hE_aesm.mul hlogT_aesm

  apply Integrable.congr _ h_target_ae.symm
  refine ⟨hprod_aesm, ?_⟩

  -- f * log(T_i) is integrable
  have hflogT_int : Integrable (fun x => f x * log (T_i x)) (Measure.pi μs) :=
    f_mul_log_condExpFirstK_integrable i.castSucc f hf_meas hf_nn hf_int hf_log_int

  -- T_i doesn't depend on coordinate i: T_i(update x i y) = T_i(x)
  have hT_indep_coord_i : ∀ x y, T_i (Function.update x i y) = T_i x := by
    intro x y
    simp only [T_i, condExpFirstK]
    congr 1 with w
    congr 1 with j
    by_cases hj : j.val < i.val
    · simp only [Fin.val_castSucc, hj, ↓reduceIte]
      have hj_ne_i : j ≠ i := Fin.ne_of_val_ne (Nat.ne_of_lt hj)
      rw [Function.update_of_ne hj_ne_i]
    · simp only [Fin.val_castSucc, hj, ↓reduceIte]

  have hmp := measurePreserving_pi_update μs i
  have hslice_int := integrable_update_slice i f hf_int

  -- log(T_i(update x i y)) = log(T_i(x)) for all y
  have hlogT_const : ∀ x y, log (T_i (Function.update x i y)) = log (T_i x) := by
    intro x y; rw [hT_indep_coord_i]

  -- The key calculation: ∫ ‖E^{(i)}[f] * log(T_i)‖₊ d(Measure.pi μs) = ∫ ‖f * log(T_i)‖₊ d(Measure.pi μs)
  calc ∫⁻ x, ‖E_i_f x * log (T_i x)‖₊ ∂(Measure.pi μs)
    -- Expand E^{(i)}[f] and use that log(T_i) is constant in coordinate i
    _ = ∫⁻ x, ‖(∫ y, f (Function.update x i y) ∂(μs i)) * log (T_i x)‖₊ ∂(Measure.pi μs) := by
        apply lintegral_congr_ae
        filter_upwards with x
        rfl
    -- Pull log(T_i) inside the integral (it doesn't depend on y)
    _ = ∫⁻ x, ‖∫ y, f (Function.update x i y) * log (T_i x) ∂(μs i)‖₊ ∂(Measure.pi μs) := by
        apply lintegral_congr_ae
        filter_upwards [hslice_int] with x hslice
        congr 1
        rw [← integral_mul_const_of_integrable hslice]
    -- Bound by ∫∫ |f * log(T_i)| via triangle inequality
    _ ≤ ∫⁻ x, ∫⁻ y, ‖f (Function.update x i y) * log (T_i x)‖₊ ∂(μs i) ∂(Measure.pi μs) := by
        apply lintegral_mono_ae
        filter_upwards with x
        calc (‖∫ y, f (Function.update x i y) * log (T_i x) ∂(μs i)‖₊ : ℝ≥0∞)
          _ ≤ ∫⁻ y, ‖f (Function.update x i y) * log (T_i x)‖₊ ∂(μs i) := by
              simp only [← enorm_eq_nnnorm]
              exact enorm_integral_le_lintegral_enorm _
    -- Use Fubini to convert to product integral
    _ = ∫⁻ p, ‖f (Function.update p.1 i p.2) * log (T_i p.1)‖₊ ∂((Measure.pi μs).prod (μs i)) := by
        symm
        exact lintegral_prod _ ((hf_meas.comp (measurable_update' (a := i))).mul
            (measurable_log.comp (hT_meas.comp measurable_fst))).nnnorm.coe_nnreal_ennreal.aemeasurable
    -- Use T_i(update x i y) = T_i(x)
    _ = ∫⁻ p, ‖f (Function.update p.1 i p.2) * log (T_i (Function.update p.1 i p.2))‖₊ ∂((Measure.pi μs).prod (μs i)) := by
        apply lintegral_congr
        intro p
        rw [hlogT_const p.1 p.2]
    -- Apply measure-preserving property
    _ = ∫⁻ z, ‖f z * log (T_i z)‖₊ ∂(Measure.pi μs) := by
        have h := hmp.lintegral_comp (hf_meas.mul (measurable_log.comp hT_meas)).nnnorm.coe_nnreal_ennreal
        exact h
    _ < ⊤ := hflogT_int.2

/-!
## Positivity Preservation for Conditional Expectations
-/

/-- For measurable, integrable, almost everywhere nonnegative `f`, on almost every
coordinate-`i` slice its prefix average at `i.succ` is positive almost everywhere
where `f` is positive. -/
private lemma condExpFirstK_pos_on_slice_ae (i : Fin n) (f : (Fin n → Ω) → ℝ)
    (hf_meas : Measurable f) (hf_nn : 0 ≤ᵐ[(Measure.pi μs)] f) (hf_int : Integrable f (Measure.pi μs)) :
    ∀ᵐ x ∂(Measure.pi μs), ∀ᵐ y ∂(μs i), 0 < f (Function.update x i y) →
      0 < condExpFirstK (μs := μs) i.succ f (Function.update x i y) := by
  let S : Set (Fin n → Ω) := {z | condExpFirstK (μs := μs) i.succ f z = 0 ∧ f z > 0}

  have hS_meas : MeasurableSet S := by
    apply MeasurableSet.inter
    · exact (condExpFirstK_measurable i.succ f hf_meas) (measurableSet_singleton 0)
    · exact measurableSet_preimage hf_meas measurableSet_Ioi

  have hS_null : (Measure.pi μs) S = 0 := by
    set φ := fun p : (Fin n → Ω) × (Fin n → Ω) =>
      (fun j : Fin n => if j.val < i.succ.val then p.1 j else p.2 j) with hφ_def

    have hφ_mp : MeasurePreserving φ ((Measure.pi μs).prod (Measure.pi μs)) (Measure.pi μs) :=
      measurePreserving_pi_select μs (fun j => j.val < i.succ.val)
    have hφ_meas : Measurable φ := hφ_mp.measurable

    have hT_φ : ∀ x y, condExpFirstK (μs := μs) i.succ f (φ (x, y)) =
        condExpFirstK (μs := μs) i.succ f x := by
      intro x y
      unfold condExpFirstK
      congr 1 with w
      simp only [hφ_def]
      congr 1 with j
      by_cases hj : j.val < i.succ.val
      · rw [ite_eq_left hj, ite_eq_left hj, ite_eq_left hj]
      · rw [ite_eq_right hj, ite_eq_right hj]

    have hφ_preimage : φ ⁻¹' S = {p : (Fin n → Ω) × (Fin n → Ω) |
        condExpFirstK (μs := μs) i.succ f p.1 = 0 ∧ f (φ p) > 0} := by
      ext ⟨x, y⟩
      simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, hT_φ x y]

    have h_meas_eq : (Measure.pi μs) S = ((Measure.pi μs).prod (Measure.pi μs)) (φ ⁻¹' S) := by
      rw [← Measure.map_apply hφ_meas hS_meas]
      rw [hφ_mp.map_eq]

    rw [h_meas_eq]

    have hfφ_nn : 0 ≤ᵐ[(Measure.pi μs).prod (Measure.pi μs)] (f ∘ φ) := hφ_mp.quasiMeasurePreserving.ae hf_nn

    have hfφ_ae_ae : ∀ᵐ x ∂(Measure.pi μs), ∀ᵐ y ∂(Measure.pi μs), 0 ≤ f (φ (x, y)) := by
      exact Measure.ae_ae_of_ae_prod hfφ_nn

    have hfφ_int : Integrable (f ∘ φ) ((Measure.pi μs).prod (Measure.pi μs)) :=
      hφ_mp.integrable_comp_of_integrable hf_int

    have hint_ae : ∀ᵐ x ∂(Measure.pi μs), Integrable (fun y => f (φ (x, y))) (Measure.pi μs) := by
      have := Integrable.prod_right_ae hfφ_int
      filter_upwards [this] with x hx
      exact hx

    have hT_eq_int : ∀ x, condExpFirstK (μs := μs) i.succ f x = ∫ y, f (φ (x, y)) ∂(Measure.pi μs) := by
      intro x
      unfold condExpFirstK
      simp only [hφ_def]

    have h_fiber_null : ∀ᵐ x ∂(Measure.pi μs), condExpFirstK (μs := μs) i.succ f x = 0 →
        ∀ᵐ y ∂(Measure.pi μs), f (φ (x, y)) ≤ 0 := by
      filter_upwards [hfφ_ae_ae, hint_ae] with x hnn hint hT_zero
      have h_int_zero : ∫ y, f (φ (x, y)) ∂(Measure.pi μs) = 0 := by
        rw [← hT_eq_int x, hT_zero]
      have h_eq_zero := (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp h_int_zero
      filter_upwards [h_eq_zero] with y hy
      simp only [Pi.zero_apply] at hy
      rw [hy]

    rw [hφ_preimage]

    have hset_meas : MeasurableSet {p : (Fin n → Ω) × (Fin n → Ω) |
        condExpFirstK (μs := μs) i.succ f p.1 = 0 ∧ f (φ p) > 0} := by
      apply MeasurableSet.inter
      · exact (condExpFirstK_measurable i.succ f hf_meas).comp measurable_fst
              (measurableSet_singleton 0)
      · exact (hf_meas.comp hφ_meas) measurableSet_Ioi

    apply Measure.measure_prod_null_of_ae_null hset_meas
    filter_upwards [h_fiber_null, hfφ_ae_ae] with x hfiber hnn
    show (Measure.pi μs) (Prod.mk x ⁻¹' {p | condExpFirstK (μs := μs) i.succ f p.1 = 0 ∧ f (φ p) > 0}) = 0

    have h_fiber_eq : Prod.mk x ⁻¹' {p | condExpFirstK (μs := μs) i.succ f p.1 = 0 ∧ f (φ p) > 0} =
        {y | condExpFirstK (μs := μs) i.succ f x = 0 ∧ f (φ (x, y)) > 0} := rfl
    rw [h_fiber_eq]

    by_cases hT : condExpFirstK (μs := μs) i.succ f x = 0
    · have hfφ_le : ∀ᵐ y ∂(Measure.pi μs), f (φ (x, y)) ≤ 0 := hfiber hT
      have h_zero_ae : ∀ᵐ y ∂(Measure.pi μs), f (φ (x, y)) = 0 := by
        filter_upwards [hnn, hfφ_le] with y hge hle
        linarith
      rw [ae_iff] at h_zero_ae
      apply measure_mono_null _ h_zero_ae
      intro y ⟨_, hpos⟩
      exact ne_of_gt hpos
    · have h_empty : {y | condExpFirstK (μs := μs) i.succ f x = 0 ∧ f (φ (x, y)) > 0} = ∅ := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro ⟨hTeq, _⟩
        exact hT hTeq
      rw [h_empty, measure_empty]

  have h_pos : ∀ᵐ z ∂(Measure.pi μs),
      0 < f z → 0 < condExpFirstK (μs := μs) i.succ f z := by
    have h_not_mem : ∀ᵐ z ∂(Measure.pi μs), z ∉ S := by
      rw [ae_iff]
      simp only [not_not]
      change (Measure.pi μs) S = 0
      exact hS_null
    filter_upwards [h_not_mem, condExpFirstK_nonneg_ae i.succ f hf_nn] with z hz hnn hpos
    exact lt_of_le_of_ne hnn (fun heq => hz ⟨heq.symm, hpos⟩)
  exact ae_pi_update μs i h_pos

/-!
## Term-wise Inequality using Entropy Duality
-/

/-- For measurable, almost everywhere nonnegative `f` with `f` and `f log f`
integrable, the integral of `f` times the logarithmic increment from prefix `i.castSucc`
to `i.succ` is bounded by the expected coordinate-`i` conditional entropy. -/
private theorem term_le_expected_condEnt (i : Fin n) (f : (Fin n → Ω) → ℝ)
    (hf_meas : Measurable f)
    (hf_nn : 0 ≤ᵐ[(Measure.pi μs)] f)
    (hf_int : Integrable f (Measure.pi μs))
    (hf_log_int : Integrable (fun x => f x * log (f x)) (Measure.pi μs)) :
    ∫ x, f x * (log (condExpFirstK (μs := μs) i.succ f x) -
                log (condExpFirstK (μs := μs) i.castSucc f x)) ∂(Measure.pi μs) ≤
    ∫ x, condEntExceptCoord (μs := μs) i f x ∂(Measure.pi μs) := by
  -- Derive integrability hypotheses from lemmas
  have hflogT_int : Integrable (fun x => f x * log (condExpFirstK (μs := μs) i.succ f x)) (Measure.pi μs) :=
    f_mul_log_condExpFirstK_integrable i.succ f hf_meas hf_nn hf_int hf_log_int
  have hflogET_int : Integrable (fun x => f x *
      log (condExpExceptCoord (μs := μs) i (condExpFirstK (μs := μs) i.succ f) x)) (Measure.pi μs) :=
    f_mul_log_condExpExceptCoord_condExpFirstK_integrable i f hf_meas hf_nn hf_int hf_log_int
  have hEflogET_int : Integrable (fun x => condExpExceptCoord (μs := μs) i f x *
      log (condExpExceptCoord (μs := μs) i (condExpFirstK (μs := μs) i.succ f) x)) (Measure.pi μs) :=
    condExpExceptCoord_mul_log_condExpFirstK_integrable i f hf_meas hf_nn hf_int hf_log_int
  have hEf_log_int : Integrable (fun x => condExpExceptCoord (μs := μs) i f x *
      log (condExpExceptCoord (μs := μs) i f x)) (Measure.pi μs) :=
    condExpExceptCoord_mul_log_integrable i f hf_meas hf_nn hf_int hf_log_int
  have h_tower : (fun x => condExpFirstK (μs := μs) i.castSucc f x) =ᵐ[(Measure.pi μs)]
      (fun x => condExpExceptCoord (μs := μs) i (condExpFirstK (μs := μs) i.succ f) x) :=
    condExpFirstK_tower i f hf_meas hf_nn hf_int

  have h_rw : (fun x => f x * (log (condExpFirstK (μs := μs) i.succ f x) -
                          log (condExpFirstK (μs := μs) i.castSucc f x))) =ᵐ[(Measure.pi μs)]
              (fun x => f x * (log (condExpFirstK (μs := μs) i.succ f x) -
                     log (condExpExceptCoord (μs := μs) i (condExpFirstK (μs := μs) i.succ f) x))) := by
    filter_upwards [h_tower] with x hx
    rw [hx]

  rw [integral_congr_ae h_rw]

  have h_indep : ∀ x y : Fin n → Ω,
      condExpExceptCoord (μs := μs) i (condExpFirstK (μs := μs) i.succ f) x =
      condExpExceptCoord (μs := μs) i (condExpFirstK (μs := μs) i.succ f) (Function.update x i (y i)) := by
    intro x y
    rw [condExpExceptCoord_update]

  -- Slice-by-slice application of entropy duality via Fubini
  have hnn_ae := ae_nonneg_slice_of_ae_nonneg i f hf_nn
  have hint_ae := integrable_update_slice i f hf_int
  have hlogint_ae := integrable_update_slice i (fun z => f z * log (f z)) hf_log_int

  set T := condExpFirstK (μs := μs) i.succ f with hT_def
  have hT_int : Integrable T (Measure.pi μs) := condExpFirstK_integrable i.succ f hf_int

  have hT_slice_int_ae := integrable_update_slice i T hT_int
  have h_condEnt_nonneg := integral_condEntExceptCoord_nonneg i f hf_nn hf_int hf_log_int

  have h_log_factor : ∀ᵐ x ∂(Measure.pi μs), f x * log (condExpExceptCoord (μs := μs) i T x) =
      f x * log (condExpFirstK (μs := μs) i.castSucc f x) := by
    filter_upwards [h_tower] with x hx
    rw [← hx]

  have h_nonneg_ae : ∀ᵐ x ∂(Measure.pi μs), 0 ≤ condEntExceptCoord (μs := μs) i f x := by
    filter_upwards [hnn_ae, hint_ae, hlogint_ae] with x hnn hint hlogint
    exact condEntExceptCoord_nonneg_at i f x hnn hint hlogint
  have h_log_const_factor : ∀ x, ∫ y, f (Function.update x i y) * log (condExpExceptCoord (μs := μs) i T x) ∂(μs i) =
      log (condExpExceptCoord (μs := μs) i T x) * condExpExceptCoord (μs := μs) i f x := by
    intro x
    have h_comm : ∀ y, f (Function.update x i y) * log (condExpExceptCoord (μs := μs) i T x) =
        log (condExpExceptCoord (μs := μs) i T x) * f (Function.update x i y) := by
      intro y; ring
    simp_rw [h_comm, integral_const_mul]
    rfl

  let Ef := condExpExceptCoord (μs := μs) i f
  let ET := condExpExceptCoord (μs := μs) i T
  let EflogT := condExpExceptCoord (μs := μs) i (fun x => f x * log (T x))
  let Eflogf := condExpExceptCoord (μs := μs) i (fun x => f x * log (f x))

  have hT_nn_ae : 0 ≤ᵐ[(Measure.pi μs)] T := condExpFirstK_nonneg_ae i.succ f hf_nn
  have hT_slice_nn_ae := ae_nonneg_slice_of_ae_nonneg i T hT_nn_ae
  have hflogT_slice_int_ae := integrable_update_slice i (fun z => f z * log (T z)) hflogT_int

  have h_slice_bound : ∀ᵐ x ∂(Measure.pi μs),
      EflogT x - Ef x * log (ET x) ≤ Eflogf x - Ef x * log (Ef x) := by
    filter_upwards [hnn_ae, hint_ae, hlogint_ae, hT_slice_nn_ae, hT_slice_int_ae, hflogT_slice_int_ae, condExpFirstK_pos_on_slice_ae i f hf_meas hf_nn hf_int] with x hnn hint hlogint hT'_nn_ae hT'_int hYlogT'_int_x hT'_pos_on_Y_raw
    set Y := fun y => f (Function.update x i y) with hY_def
    set T' := fun y => T (Function.update x i y) with hT'_def
    have hEf_eq : Ef x = ∫ y, Y y ∂(μs i) := rfl
    have hET_eq : ET x = ∫ y, T' y ∂(μs i) := rfl
    have hEflogT_eq : EflogT x = ∫ y, Y y * log (T' y) ∂(μs i) := rfl
    have hEflogf_eq : Eflogf x = ∫ y, Y y * log (Y y) ∂(μs i) := rfl
    have hT'_nn : ∀ᵐ y ∂(μs i), 0 ≤ T' y := hT'_nn_ae
    by_cases hET_pos : 0 < ET x
    · -- Case: E[T'] > 0, apply the real Gibbs inequality
      have h_update : Measurable (Function.update x i) := measurable_update x
      have hY_meas : Measurable Y := hf_meas.comp h_update
      have hT'_meas : Measurable T' := (condExpFirstK_measurable i.succ f hf_meas).comp h_update

      have hT'_pos_on_Y : ∀ᵐ y ∂(μs i), 0 < Y y → 0 < T' y := hT'_pos_on_Y_raw
      have h_real_bound := LogSobolev.entropy_ge_integral_log_real (μ := μs i)
        Y hY_meas hnn hint hlogint T' hT'_meas hT'_nn hT'_int hET_pos hT'_pos_on_Y
      have hYlogT'_int : Integrable (fun y => Y y * log (T' y)) (μs i) := hYlogT'_int_x
      set c := log (∫ y', T' y' ∂μs i)
      calc EflogT x - Ef x * log (ET x)
          = ∫ y, Y y * log (T' y) ∂μs i - Ef x * log (ET x) := by rw [hEflogT_eq]
        _ = ∫ y, Y y * log (T' y) ∂μs i - (∫ y, Y y ∂μs i) * log (∫ y, T' y ∂μs i) := by
            rw [hEf_eq, hET_eq]
        _ = ∫ y, Y y * (log (T' y) - c) ∂μs i := by
            have h_const : (∫ y, Y y ∂μs i) * c = ∫ y, Y y * c ∂μs i :=
              (integral_mul_const_of_integrable hint).symm
            rw [h_const]
            symm
            rw [← integral_sub hYlogT'_int (hint.mul_const c)]
            apply integral_congr_ae; filter_upwards with y; ring
        _ ≤ LogSobolev.entropy (μs i) Y := h_real_bound
        _ = Eflogf x - Ef x * log (Ef x) := by
            unfold LogSobolev.entropy
            rw [hEflogf_eq, hEf_eq]

    · -- Case: E[T'] = 0 (since T' ≥ 0), so LHS = 0 ≤ RHS
      have hET_nonneg : 0 ≤ ET x := integral_nonneg_of_ae hT'_nn
      have hET_zero : ET x = 0 := le_antisymm (le_of_not_gt hET_pos) hET_nonneg
      have hT'_zero_ae : ∀ᵐ y ∂(μs i), T' y = 0 := by
        have hint_T' : Integrable T' (μs i) := hT'_int
        exact (integral_eq_zero_iff_of_nonneg_ae hT'_nn hint_T').mp hET_zero
      have hLHS_zero : EflogT x - Ef x * log (ET x) = 0 := by
        have hEflogT_zero : EflogT x = 0 := by
          rw [hEflogT_eq]
          have h_integrand_zero : ∀ᵐ y ∂(μs i), Y y * log (T' y) = 0 := by
            filter_upwards [hT'_zero_ae] with y hy
            simp only [hy, log_zero, mul_zero]
          rw [integral_congr_ae h_integrand_zero, integral_zero]
        simp only [hEflogT_zero, hET_zero, log_zero, mul_zero, sub_zero]
      rw [hLHS_zero]
      exact condEntExceptCoord_nonneg_at i f x hnn hint hlogint
  have hRHS_eq : ∫ x, condEntExceptCoord (μs := μs) i f x ∂(Measure.pi μs) =
      ∫ x, (Eflogf x - Ef x * log (Ef x)) ∂(Measure.pi μs) := by
    apply integral_congr_ae
    filter_upwards with x
    rfl

  have hLHS_eq : ∫ x, f x * (log (T x) - log (condExpExceptCoord (μs := μs) i T x)) ∂(Measure.pi μs) =
      ∫ x, (EflogT x - Ef x * log (ET x)) ∂(Measure.pi μs) := by
    have h1 : ∫ x, f x * (log (T x) - log (condExpExceptCoord (μs := μs) i T x)) ∂(Measure.pi μs) =
              ∫ x, f x * log (T x) ∂(Measure.pi μs) - ∫ x, f x * log (condExpExceptCoord (μs := μs) i T x) ∂(Measure.pi μs) := by
      have h_eq : ∀ x, f x * (log (T x) - log (condExpExceptCoord (μs := μs) i T x)) =
                  f x * log (T x) - f x * log (condExpExceptCoord (μs := μs) i T x) := by
        intro x; ring
      rw [integral_congr_ae (Eventually.of_forall h_eq)]
      exact integral_sub hflogT_int hflogET_int
    have h2 : ∫ x, f x * log (T x) ∂(Measure.pi μs) = ∫ x, EflogT x ∂(Measure.pi μs) := by
      symm
      exact condExpExceptCoord_expectation i (fun x => f x * log (T x)) hflogT_int
    have h3 : ∫ x, f x * log (condExpExceptCoord (μs := μs) i T x) ∂(Measure.pi μs) =
              ∫ x, Ef x * log (ET x) ∂(Measure.pi μs) := by
      have h_commute_l : ∀ x, f x * log (condExpExceptCoord (μs := μs) i T x) =
                              log (condExpExceptCoord (μs := μs) i T x) * f x := by intro x; ring
      have h_commute_r : ∀ x, Ef x * log (ET x) = log (ET x) * Ef x := by intro x; ring
      simp_rw [h_commute_l, h_commute_r]
      have h_cond_exp_factor : ∀ x, condExpExceptCoord (μs := μs) i (fun z => log (ET z) * f z) x =
          log (ET x) * Ef x := by
        intro x
        simp only [condExpExceptCoord, Ef, ET]
        have h_ET_const : ∀ y, condExpExceptCoord (μs := μs) i T (Function.update x i y) =
                               condExpExceptCoord (μs := μs) i T x := by
          intro y
          have := h_indep x (Function.update x i y)
          simp only [Function.update_self] at this
          exact this.symm
        have h_integrand_eq : ∀ y, log (condExpExceptCoord (μs := μs) i T (Function.update x i y)) *
                                   f (Function.update x i y) =
                                   log (condExpExceptCoord (μs := μs) i T x) * f (Function.update x i y) := by
          intro y
          rw [h_ET_const y]
        calc ∫ y, log (condExpExceptCoord i T (Function.update x i y)) * f (Function.update x i y) ∂μs i
            = ∫ y, log (condExpExceptCoord i T x) * f (Function.update x i y) ∂μs i := by
                apply integral_congr_ae; filter_upwards with y; exact h_integrand_eq y
          _ = log (condExpExceptCoord i T x) * ∫ y, f (Function.update x i y) ∂μs i :=
                integral_const_mul _ _
          _ = log (condExpExceptCoord i T x) * condExpExceptCoord i f x := rfl
      calc ∫ x, log (condExpExceptCoord (μs := μs) i T x) * f x ∂(Measure.pi μs)
          = ∫ x, condExpExceptCoord (μs := μs) i (fun z => log (ET z) * f z) x ∂(Measure.pi μs) := by
              symm
              apply condExpExceptCoord_expectation
              have h_comm : (fun x => log (ET x) * f x) = (fun x => f x * log (ET x)) := by
                ext x; ring
              rw [h_comm]
              exact hflogET_int
        _ = ∫ x, log (ET x) * Ef x ∂(Measure.pi μs) := by
              apply integral_congr_ae
              filter_upwards with x
              exact h_cond_exp_factor x
    rw [h1, h2, h3]
    symm
    apply integral_sub
    · exact condExpExceptCoord_integrable i (fun x => f x * log (T x)) hflogT_int
    · exact hEflogET_int

  rw [hRHS_eq, hLHS_eq]
  apply integral_mono_ae
  · apply Integrable.sub
    · exact condExpExceptCoord_integrable i (fun x => f x * log (T x)) hflogT_int
    · exact hEflogET_int
  · exact condEntExceptCoord_integrable' i f hf_log_int hEf_log_int
  · exact h_slice_bound

/-!
## Main Theorem: Subadditivity of Entropy
-/

/-- For measurable, almost everywhere nonnegative `f` on a finite product of
probability spaces, if `f` and `f log f` are integrable, its entropy is bounded by
the sum of its expected single-coordinate conditional entropies. -/
theorem entropy_subadditive (f : (Fin n → Ω) → ℝ)
    (hf_meas : Measurable f)
    (hf_nn : 0 ≤ᵐ[(Measure.pi μs)] f)
    (hf_int : Integrable f (Measure.pi μs))
    (hf_log_int : Integrable (fun x => f x * log (f x)) (Measure.pi μs)) :
    LogSobolev.entropy (Measure.pi μs) f ≤ ∑ i : Fin n, ∫ x, condEntExceptCoord (μs := μs) i f x ∂(Measure.pi μs) := by
  unfold LogSobolev.entropy

  rcases Nat.eq_zero_or_pos n with hn | hn
  · -- n = 0: f is constant on the trivial space, so Ent(f) = 0
    subst hn
    simp only [Fin.sum_univ_zero]
    have h_const : ∀ x y : Fin 0 → Ω, x = y := fun x y => funext (fun i => Fin.elim0 i)
    have hf_const_val : ∀ x y : Fin 0 → Ω, f x = f y := fun x y => by rw [h_const x y]
    have pt : Fin 0 → Ω := Fin.elim0
    have hf_eq_pt : ∀ x, f x = f pt := fun x => hf_const_val x pt
    have hflog_eq_pt : ∀ x, f x * log (f x) = f pt * log (f pt) := fun x => by rw [hf_eq_pt x]
    conv_lhs =>
      arg 1
      rw [integral_eq_const (Eventually.of_forall hflog_eq_pt)]
    conv_lhs =>
      arg 2
      arg 1
      rw [integral_eq_const (Eventually.of_forall hf_eq_pt)]
    conv_lhs =>
      arg 2
      arg 2
      arg 1
      rw [integral_eq_const (Eventually.of_forall hf_eq_pt)]
    ring_nf
    exact le_refl 0

  · -- n > 0: use telescoping + term bounds
    have h_tele := entropy_telescoping_pointwise (μs := μs) f

    have h_term_bound : ∀ i : Fin n,
        ∫ x, f x * (log (condExpFirstK (μs := μs) i.succ f x) -
                    log (condExpFirstK (μs := μs) i.castSucc f x)) ∂(Measure.pi μs) ≤
        ∫ x, condEntExceptCoord (μs := μs) i f x ∂(Measure.pi μs) := by
      intro i
      exact term_le_expected_condEnt i f hf_meas hf_nn hf_int hf_log_int

    have h_sum_eq_ent : ∫ x, f x * (log (f x) - log (∫ z, f z ∂(Measure.pi μs))) ∂(Measure.pi μs) =
        ∑ i : Fin n, ∫ x, f x * (log (condExpFirstK (μs := μs) i.succ f x) -
                                  log (condExpFirstK (μs := μs) i.castSucc f x)) ∂(Measure.pi μs) := by
      have h_ae : ∀ x, f x * (log (f x) - log (∫ z, f z ∂(Measure.pi μs))) =
          ∑ i : Fin n, f x * (log (condExpFirstK (μs := μs) i.succ f x) -
                               log (condExpFirstK (μs := μs) i.castSucc f x)) := h_tele
      rw [integral_congr_ae (Eventually.of_forall h_ae)]
      have h_term_int : ∀ i : Fin n, Integrable (fun x => f x *
          (log (condExpFirstK (μs := μs) i.succ f x) -
           log (condExpFirstK (μs := μs) i.castSucc f x))) (Measure.pi μs) := by
        intro i
        have h_tower : (fun x => condExpFirstK (μs := μs) i.castSucc f x) =ᵐ[(Measure.pi μs)]
            (fun x => condExpExceptCoord (μs := μs) i (condExpFirstK (μs := μs) i.succ f) x) :=
          condExpFirstK_tower i f hf_meas hf_nn hf_int
        have h_eq : (fun x => f x * (log (condExpFirstK (μs := μs) i.succ f x) -
                     log (condExpFirstK (μs := μs) i.castSucc f x))) =ᵐ[(Measure.pi μs)]
            (fun x => f x * (log (condExpFirstK (μs := μs) i.succ f x) -
                     log (condExpExceptCoord (μs := μs) i (condExpFirstK (μs := μs) i.succ f) x))) := by
          filter_upwards [h_tower] with x hx
          rw [hx]
        apply Integrable.congr _ h_eq.symm
        have h_decomp : ∀ x, f x * (log (condExpFirstK (μs := μs) i.succ f x) -
            log (condExpExceptCoord (μs := μs) i (condExpFirstK (μs := μs) i.succ f) x)) =
            f x * log (condExpFirstK (μs := μs) i.succ f x) -
            f x * log (condExpExceptCoord (μs := μs) i (condExpFirstK (μs := μs) i.succ f) x) := by
          intro x; ring
        simp_rw [h_decomp]
        exact Integrable.sub
          (f_mul_log_condExpFirstK_integrable i.succ f hf_meas hf_nn hf_int hf_log_int)
          (f_mul_log_condExpExceptCoord_condExpFirstK_integrable i f hf_meas hf_nn hf_int hf_log_int)
      rw [integral_finsetSum Finset.univ (fun i _ => h_term_int i)]

    have h_ent_eq : LogSobolev.entropy (Measure.pi μs) f =
        ∫ x, f x * (log (f x) - log (∫ z, f z ∂(Measure.pi μs))) ∂(Measure.pi μs) := by
      unfold LogSobolev.entropy
      rw [sub_eq_iff_eq_add]
      have h_const_factor : ∫ x, f x * log (∫ z, f z ∂(Measure.pi μs)) ∂(Measure.pi μs) =
          log (∫ z, f z ∂(Measure.pi μs)) * ∫ x, f x ∂(Measure.pi μs) := by
        have h1 : ∫ x, f x * log (∫ z, f z ∂(Measure.pi μs)) ∂(Measure.pi μs) = ∫ x, log (∫ z, f z ∂(Measure.pi μs)) * f x ∂(Measure.pi μs) := by
          apply integral_congr_ae
          filter_upwards with x
          ring
        rw [h1, integral_const_mul]
      have h_decomp : ∫ x, f x * (log (f x) - log (∫ z, f z ∂(Measure.pi μs))) ∂(Measure.pi μs) =
          ∫ x, f x * log (f x) ∂(Measure.pi μs) - ∫ x, f x * log (∫ z, f z ∂(Measure.pi μs)) ∂(Measure.pi μs) := by
        rw [← integral_sub hf_log_int]
        · apply integral_congr_ae
          filter_upwards with x
          ring
        · exact hf_int.mul_const _
      rw [h_decomp, h_const_factor]
      ring

    have h_goal : ∫ x, f x * log (f x) ∂(Measure.pi μs) - (∫ x, f x ∂(Measure.pi μs)) * log (∫ x, f x ∂(Measure.pi μs)) =
        LogSobolev.entropy (Measure.pi μs) f := rfl
    rw [h_goal, h_ent_eq, h_sum_eq_ent]
    apply Finset.sum_le_sum
    intro i _
    exact h_term_bound i

end SubAddEnt

end
