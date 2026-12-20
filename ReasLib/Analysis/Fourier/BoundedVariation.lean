/-
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.BoundedVariation
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Architect
public import ReasLib.Analysis.Fourier.Decay

/-!
# Fourier transforms of functions of bounded variation

The L¹ error in replacing a density by a forward difference quotient
of its primitive is at most the step size times total variation.
This gives the Fourier derivative formula under a two-point integral
identity, with no pointwise differentiability requirement.
-/

public section

open Real MeasureTheory Filter Set FourierTransform Asymptotics
open Complex hiding log
open scoped Topology ComplexConjugate

namespace BoundedVariationOn

/-- Cumulative variation bounds the change of the function between two points. -/
private lemma norm_sub_le_cumulativeVariation (f : ℝ → ℂ)
    (hf : BoundedVariationOn f univ) {x y : ℝ} (hxy : x ≤ y) :
    ‖f y - f x‖ ≤ (eVariationOn f (Iic y)).toReal - (eVariationOn f (Iic x)).toReal := by
  have hfinite (s : Set ℝ) : eVariationOn f s ≠ ⊤ :=
    ((eVariationOn.mono f (subset_univ s)).trans_lt hf.lt_top).ne
  have hadd : eVariationOn f (Iic y) =
      eVariationOn f (Iic x) + eVariationOn f (Icc x y) := by
    rw [← Iic_union_Icc_eq_Iic hxy, eVariationOn.union f isGreatest_Iic (isLeast_Icc hxy)]
  have hle : edist (f y) (f x) ≤ eVariationOn f (Icc x y) :=
    eVariationOn.edist_le f (right_mem_Icc.mpr hxy) (left_mem_Icc.mpr hxy)
  have hle' := ENNReal.toReal_mono (hfinite _) hle
  rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg, dist_eq_norm] at hle'
  rw [hadd, ENNReal.toReal_add (hfinite _) (hfinite _), add_sub_cancel_left]
  exact hle'

private lemma integrable_cumulativeVariationDifference (v : ℝ → ℝ) (V : ℝ)
    (hv : Monotone v) (hv₀ : ∀ x, 0 ≤ v x) (hvV : ∀ x, v x ≤ V)
    (h : ℝ) (hh : 0 ≤ h) :
    Integrable (fun x ↦ v (x + h) - v x) ∧ (∫ x, (v (x + h) - v x)) ≤ h * V := by
  let δ : ℝ → ℝ := fun x ↦ v (x + h) - v x
  have hδ₀ (x : ℝ) : 0 ≤ δ x := sub_nonneg.mpr (hv (le_add_of_nonneg_right hh))
  have hmono : Monotone (fun x ↦ v (x + h)) := fun _ _ hxy ↦ hv (by linarith)
  have hlocal (a b : ℝ) : IntervalIntegrable δ volume a b :=
    hmono.intervalIntegrable.sub hv.intervalIntegrable
  have hbound (a b : ℝ) : (∫ x in a..b, δ x) ≤ h * V := by
    calc
      _ = (∫ x in b..b + h, v x) - ∫ x in a..a + h, v x := by
        dsimp [δ]
        rw [intervalIntegral.integral_sub hmono.intervalIntegrable hv.intervalIntegrable,
          intervalIntegral.integral_comp_add_right]
        have h₁ : ((∫ x in a..b, v x) + ∫ x in b..b + h, v x) = ∫ x in a..b + h, v x :=
          intervalIntegral.integral_add_adjacent_intervals hv.intervalIntegrable hv.intervalIntegrable
        have h₂ : ((∫ x in a..a + h, v x) + ∫ x in a + h..b + h, v x) = ∫ x in a..b + h, v x :=
          intervalIntegral.integral_add_adjacent_intervals hv.intervalIntegrable hv.intervalIntegrable
        linarith
      _ ≤ h * V := by
        have hupper : (∫ x in b..b + h, v x) ≤ ∫ _ in b..b + h, V :=
          intervalIntegral.integral_mono_on (le_add_of_nonneg_right hh)
            hv.intervalIntegrable intervalIntegrable_const (fun x _ ↦ hvV x)
        have hlow : 0 ≤ ∫ x in a..a + h, v x :=
          intervalIntegral.integral_nonneg (le_add_of_nonneg_right hh) (fun x _ ↦ hv₀ x)
        simp only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at hupper
        linarith
  have ha : Tendsto (fun x : ℝ ↦ -x) atTop atBot := tendsto_neg_atTop_atBot
  have hb : Tendsto (fun x : ℝ ↦ x) atTop atTop := tendsto_id
  have hδ : Integrable δ := by
    apply integrable_of_intervalIntegral_norm_bounded (h * V)
      (fun x ↦ (hlocal (-x) x).1) ha hb
    have hnorm (x : ℝ) : ‖δ x‖ = δ x := Real.norm_of_nonneg (hδ₀ x)
    simp only [hnorm]
    exact Eventually.of_forall fun x ↦ hbound (-x) x
  exact ⟨hδ, le_of_tendsto (intervalIntegral_tendsto_integral hδ ha hb)
    (Eventually.of_forall fun x ↦ hbound (-x) x)⟩

private lemma integral_norm_sub_translate_le_variation (ψ : ℝ → ℂ) (hψ : Integrable ψ)
    (hvar : BoundedVariationOn ψ univ) (h : ℝ) (hh : 0 ≤ h) :
    (∫ x, ‖ψ (x + h) - ψ x‖) ≤ h * (eVariationOn ψ univ).toReal := by
  let v : ℝ → ℝ := fun x ↦ (eVariationOn ψ (Iic x)).toReal
  have hfinite (s : Set ℝ) : eVariationOn ψ s ≠ ⊤ :=
    ((eVariationOn.mono ψ (subset_univ s)).trans_lt hvar.lt_top).ne
  have hv : Monotone v := fun _ _ hab ↦
    ENNReal.toReal_mono (hfinite _) (eVariationOn.mono ψ (Iic_subset_Iic.mpr hab))
  have hvV (x : ℝ) : v x ≤ (eVariationOn ψ univ).toReal :=
    ENNReal.toReal_mono hvar (eVariationOn.mono ψ (subset_univ _))
  obtain ⟨hδ, hbound⟩ := integrable_cumulativeVariationDifference v _
    hv (fun _ ↦ ENNReal.toReal_nonneg) hvV h hh
  have htranslate : Integrable (fun x ↦ ψ (x + h)) :=
    (measurePreserving_add_right volume h).integrable_comp_of_integrable hψ
  exact (integral_mono (htranslate.sub hψ).norm hδ
    (fun x ↦ norm_sub_le_cumulativeVariation ψ hvar (le_add_of_nonneg_right hh))).trans hbound

private lemma hasDerivAt_fourierTranslationPhase (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * (↑(2 * Real.pi * u) * Complex.I)))
      (↑(2 * Real.pi * u) * Complex.I) 0 := by
  let c : ℂ := ↑(2 * Real.pi * u) * Complex.I
  have hd : HasDerivAt (fun z : ℂ ↦ Complex.exp (z * c)) c (0 : ℂ) := by
    simpa [Function.comp_def] using (Complex.hasDerivAt_exp (0 * c)).comp (0 : ℂ)
      ((hasDerivAt_id (0 : ℂ)).mul_const c)
  exact hd.comp_ofReal

private lemma fourier_translate_eq (ψ : ℝ → ℂ) (u h : ℝ) :
    𝓕 (fun x ↦ ψ (x + h)) u = Complex.exp ((h : ℂ) * (↑(2 * Real.pi * u) * Complex.I)) *
      𝓕 ψ u := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul, ← integral_const_mul]
  calc
    _ = ∫ x : ℝ, Complex.exp ((h : ℂ) * (↑(2 * Real.pi * u) * Complex.I)) *
        (Complex.exp (↑(-2 * Real.pi * (x + h) * u) * Complex.I) * ψ (x + h)) := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    _ = _ := integral_add_right_eq_self
      (fun x : ℝ ↦ Complex.exp ((h : ℂ) * (↑(2 * Real.pi * u) * Complex.I)) * (Complex.exp (↑(-2 * Real.pi * x * u) * Complex.I) * ψ x)) h

@[blueprint "prelim-decay-2"
  (title := "Preliminary decay bound II")
  (statement := /--
If $\psi:\R \to \C$ is absolutely integrable and of bounded variation, then
$$ |\hat \psi(u)| \leq \| \psi \|_{TV} / 2\pi |u| $$
for all non-zero $u \in \R$.
  -/)
  (proof := /--
  Bound the integral of the norm of a translate difference by the translation distance times the
  total variation, then differentiate the Fourier translation phase at zero. -/)
  (latexEnv := "lemma")
  (discussion := 562)]
theorem norm_fourier_le {ψ : ℝ → ℂ} (hvar : BoundedVariationOn ψ univ)
    (hψ : Integrable ψ) (u : ℝ) (hu : u ≠ 0) :
    ‖𝓕 ψ u‖ ≤ (eVariationOn ψ Set.univ).toReal / (2 * Real.pi * ‖u‖) := by
  let c : ℂ := ↑(2 * Real.pi * u) * Complex.I
  let V := (eVariationOn ψ Set.univ).toReal
  let phase : ℝ → ℂ := fun t ↦ Complex.exp ((t : ℂ) * c)
  have hphase : HasDerivAt phase c 0 := hasDerivAt_fourierTranslationPhase u
  have hphase_zero : phase 0 = 1 := by simp [phase]
  have hc : ‖c‖ = 2 * Real.pi * ‖u‖ := by
    simp [c, Real.norm_of_nonneg Real.pi_pos.le]
  have hpos : 0 < 2 * Real.pi * ‖u‖ := by positivity
  apply (le_div_iff₀ hpos).2
  rw [← hc, mul_comm]
  have hlim : Tendsto (fun t ↦ ‖t⁻¹ • (phase t - 1)‖ * ‖𝓕 ψ u‖) (𝓝[>] 0)
      (𝓝 (‖c‖ * ‖𝓕 ψ u‖)) := by
    simpa [hphase_zero] using hphase.tendsto_slope_zero_right.norm.mul tendsto_const_nhds
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  have htranslate : Integrable (fun x ↦ ψ (x + h)) :=
    (measurePreserving_add_right volume h).integrable_comp_of_integrable hψ
  have hsub : 𝓕 (fun x ↦ ψ (x + h) - ψ x) u = (phase h - 1) * 𝓕 ψ u := by
    rw [fourier_sub_apply htranslate hψ, fourier_translate_eq ψ u h, sub_mul, one_mul]
  have hle := (Real.norm_fourier_le_integral_norm (fun x ↦ ψ (x + h) - ψ x) u).trans
    (integral_norm_sub_translate_le_variation ψ hψ hvar h hh.le)
  rw [hsub, norm_mul] at hle
  rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hh, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hh.le)).trans
    (by simp [hh.ne'])


variable {g ψ : ℝ → ℂ}

/-- Fourier differentiation for a primitive of a bounded variation function.
Integrability of the primitive implies integrability of its density. -/
theorem integrable_and_fourier_eq_of_primitive (hvar : BoundedVariationOn g univ)
    (hψ : Integrable ψ) (hftc : ∀ a b : ℝ, ψ b - ψ a = ∫ t in a..b, g t) :
    Integrable g ∧ ∀ u : ℝ, 𝓕 g u = ↑(2 * Real.pi * u) * Complex.I * 𝓕 ψ u := by
  let v : ℝ → ℝ := fun x ↦ (eVariationOn g (Iic x)).toReal
  let V := (eVariationOn g Set.univ).toReal
  let δ : ℝ → ℝ → ℝ := fun t x ↦ v (x + t) - v x
  let q : ℝ → ℝ → ℂ := fun t x ↦ t⁻¹ • (ψ (x + t) - ψ x)
  have hfinite (s : Set ℝ) : eVariationOn g s ≠ ⊤ :=
    ((eVariationOn.mono g (subset_univ s)).trans_lt hvar.lt_top).ne
  have hv : Monotone v := fun _ _ hab ↦
    ENNReal.toReal_mono (hfinite _) (eVariationOn.mono g (Iic_subset_Iic.mpr hab))
  have hvV (x : ℝ) : v x ≤ V :=
    ENNReal.toReal_mono hvar (eVariationOn.mono g (subset_univ _))
  have hδ (t : ℝ) (ht : 0 ≤ t) : Integrable (δ t) ∧ (∫ x, δ t x) ≤ t * V :=
    integrable_cumulativeVariationDifference v V hv (fun _ ↦ ENNReal.toReal_nonneg) hvV t ht
  have hlocal (a b : ℝ) : IntervalIntegrable g volume a b := by
    rw [intervalIntegrable_iff]
    apply IntegrableOn.of_bound (by simp)
      hvar.stronglyMeasurable.aestronglyMeasurable (V + ‖g 0‖)
    filter_upwards [] with x
    have h₁ := ENNReal.toReal_mono hvar
      (eVariationOn.edist_le g (s := Set.univ) (Set.mem_univ x) (Set.mem_univ (0 : ℝ)))
    rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg, dist_eq_norm] at h₁
    exact (norm_le_norm_sub_add (g x) (g 0)).trans (add_le_add_left h₁ _)
  have htranslate (t : ℝ) : Integrable (fun x ↦ ψ (x + t)) :=
    (measurePreserving_add_right volume t).integrable_comp_of_integrable hψ
  have hq (t : ℝ) : Integrable (q t) := (htranslate t |>.sub hψ).smul t⁻¹
  have herror (t x : ℝ) (ht : 0 < t) : ‖q t x - g x‖ ≤ δ t x := by
    have hxt : x ≤ x + t := le_add_of_nonneg_right ht.le
    have hbound (y : ℝ) (hy : y ∈ Icc x (x + t)) : ‖g y - g x‖ ≤ δ t x :=
      (norm_sub_le_cumulativeVariation g hvar hy.1).trans
        (sub_le_sub_right (hv hy.2) _)
    have hrepr : (∫ y in x..x + t, (g y - g x)) =
        ψ (x + t) - ψ x - t • g x := by
      rw [intervalIntegral.integral_sub (hlocal x (x + t)) intervalIntegrable_const,
        ← hftc x (x + t), intervalIntegral.integral_const, add_sub_cancel_left]
    have herr : ‖ψ (x + t) - ψ x - t • g x‖ ≤ t * δ t x := by
      rw [← hrepr]
      apply (intervalIntegral.norm_integral_le_integral_norm hxt).trans
      have hle : (∫ y in x..x + t, ‖g y - g x‖) ≤ ∫ _ in x..x + t, δ t x :=
        intervalIntegral.integral_mono_on hxt
          ((hlocal x (x + t)).sub intervalIntegrable_const).norm intervalIntegrable_const hbound
      simpa only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] using hle
    have hscale : q t x - g x = t⁻¹ • (ψ (x + t) - ψ x - t • g x) := by
      dsimp only [q]
      conv_rhs => rw [smul_sub, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    rw [hscale, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos ht]
    exact (mul_le_mul_of_nonneg_left herr (inv_nonneg.mpr ht.le)).trans (by simp [ht.ne'])
  have hg : Integrable g := by
    apply ((hq 1).norm.add (hδ 1 zero_le_one).1).mono' hvar.stronglyMeasurable.aestronglyMeasurable
    filter_upwards [] with x
    have hb := herror 1 x zero_lt_one
    calc
      ‖g x‖ ≤ ‖q 1 x‖ + ‖q 1 x - g x‖ := by
        rw [← norm_sub_rev]
        exact (norm_le_norm_sub_add (g x) (q 1 x)).trans_eq (add_comm _ _)
      _ ≤ _ := add_le_add_right hb _

  refine ⟨hg, fun u ↦ ?_⟩
  have hdom : Tendsto (fun t ↦ 𝓕 (q t) u) (𝓝[>] (0 : ℝ)) (𝓝 (𝓕 g u)) := by
    rw [← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm' ?_ (show Tendsto (fun t : ℝ ↦ t * V) (𝓝[>] 0) (𝓝 0) by
      simpa only [zero_mul] using (show Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0)
        from nhdsWithin_le_nhds).mul_const V)
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [← fourier_sub_apply (hq t) hg]
    refine (Real.norm_fourier_le_integral_norm _ _).trans ?_
    exact (integral_mono ((hq t).sub hg).norm (hδ t ht.le).1 (fun x ↦ herror t x ht)).trans
      (hδ t ht.le).2
  let c : ℂ := ↑(2 * Real.pi * u) * Complex.I
  let phase : ℝ → ℂ := fun t ↦ Complex.exp ((t : ℂ) * c)
  have hphase : HasDerivAt phase c 0 := hasDerivAt_fourierTranslationPhase u
  have hphase_zero : phase 0 = 1 := by simp [phase]
  have htranslate_limit : Tendsto (fun t ↦ 𝓕 (q t) u) (𝓝[>] (0 : ℝ))
      (𝓝 (c * 𝓕 ψ u)) := by
    refine ((hphase.tendsto_slope_zero_right.mul tendsto_const_nhds).congr' ?_)
    filter_upwards [] with t
    simp only [zero_add, hphase_zero, q, Complex.real_smul, fourier_const_mul_apply, fourier_sub_apply (htranslate t) hψ,
      fourier_translate_eq ψ u t, sub_mul, one_mul, mul_assoc]
    simp [phase, c, mul_assoc]
  exact tendsto_nhds_unique hdom htranslate_limit

@[blueprint "prelim-decay-3"
  (title := "Preliminary decay bound III")
  (statement := /--
If $\psi:\R \to \C$ is absolutely integrable, absolutely continuous, and $\psi'$ is of bounded
variation, then
$$ |\hat \psi(u)| \leq \| \psi' \|_{TV} / (2\pi |u|)^2$$
for all non-zero $u \in \R$.
  -/)
  (proof := /--
  The bounded variation of the derivative gives an integrable bound for the difference quotients.
  Pass to the limit in the Fourier transform, then apply the first decay estimate to the derivative.
  -/)
  (proofUses := ["prelim-decay-2"])
  (latexEnv := "lemma")
  (discussion := 563)]
theorem norm_fourier_primitive_le (hvar : BoundedVariationOn g univ)
    (hψ : Integrable ψ) (hftc : ∀ a b : ℝ, ψ b - ψ a = ∫ t in a..b, g t)
    (u : ℝ) (hu : u ≠ 0) :
    ‖𝓕 ψ u‖ ≤ (eVariationOn g univ).toReal / (2 * π * ‖u‖) ^ 2 := by
  obtain ⟨hg, he⟩ := hvar.integrable_and_fourier_eq_of_primitive hψ hftc
  have hfourier := he u
  let c : ℂ := ↑(2 * Real.pi * u) * Complex.I
  have hc : ‖c‖ = 2 * Real.pi * ‖u‖ := by simp [c, Real.norm_of_nonneg Real.pi_pos.le]
  have hd : 0 < 2 * Real.pi * ‖u‖ := by positivity
  have hdecay := hvar.norm_fourier_le hg u hu
  rw [hfourier, norm_mul, hc] at hdecay
  apply (le_div_iff₀ (sq_pos_of_pos hd)).2
  have hmul := (le_div_iff₀ hd).1 hdecay
  simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using hmul


private theorem norm_fourier_primitive_le_div_sq (hvar : BoundedVariationOn g univ)
    (hψ : Integrable ψ) (hftc : ∀ a b : ℝ, ψ b - ψ a = ∫ t in a..b, g t)
    (u : ℝ) (hu : u ≠ 0) :
    ‖𝓕 ψ u‖ ≤ (eVariationOn g univ).toReal / (2 * π) ^ 2 / u ^ 2 := by
  simpa only [div_div_eq_mul_div, Real.norm_eq_abs, mul_pow, sq_abs, ← div_mul_eq_div_div]
    using hvar.norm_fourier_primitive_le hψ hftc u hu


@[blueprint "decay-alt"
  (title := "Decay bound, alternate form")
  (statement := /--
If $\psi:\R \to \C$ is absolutely
integrable, absolutely continuous, and $\psi'$ is of bounded variation, then
$$ |\hat \psi(u)| \leq ( \|\psi\|_1 + \| \psi' \|_{TV} / (2\pi)^2) / (1+|u|^2)$$
for all $u \in \R$.  -/)
  (proof := /-- Should follow from previous lemmas. -/)
  (proofUses := ["prelim-decay", "prelim-decay-3", "decay"])
  (latexEnv := "lemma")
  (discussion := 564)]
theorem norm_fourier_primitive_le_one_add_sq (hvar : BoundedVariationOn g univ)
    (hψ : Integrable ψ) (hftc : ∀ a b : ℝ, ψ b - ψ a = ∫ t in a..b, g t) (u : ℝ) :
    ‖𝓕 ψ u‖ ≤ ((∫ t, ‖ψ t‖) + (eVariationOn g Set.univ).toReal / (2 * π) ^ 2) /
      (1 + ‖u‖ ^ 2) :=
  Real.norm_fourier_le_one_add_sq (hvar.norm_fourier_primitive_le_div_sq hψ hftc) u

theorem isBigO_fourier_primitive (hvar : BoundedVariationOn g univ)
    (hψ : Integrable ψ) (hftc : ∀ a b : ℝ, ψ b - ψ a = ∫ t in a..b, g t) :
    𝓕 ψ =O[cofinite] fun u : ℝ ↦ 1 / u ^ 2 :=
  Real.isBigO_fourier_of_div_sq (hvar.norm_fourier_primitive_le_div_sq hψ hftc)

theorem integrable_fourier_primitive (hvar : BoundedVariationOn g univ)
    (hψ : Integrable ψ) (hftc : ∀ a b : ℝ, ψ b - ψ a = ∫ t in a..b, g t) :
    Integrable (𝓕 ψ) :=
  Real.integrable_fourier_of_div_sq hψ (hvar.norm_fourier_primitive_le_div_sq hψ hftc)

end BoundedVariationOn
