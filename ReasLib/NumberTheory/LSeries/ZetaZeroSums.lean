/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.NumberTheory.LSeries.ZetaHadamard
public import ReasLib.NumberTheory.LSeries.ZetaZeroCounting
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma

/-!
# The nontrivial zeros as a weighted divisor

The divisor of ξ consists of the zeros of ζ in the open strip, with the
same multiplicities. Grouping its canonical-product series by point gives
both convergence above exponent one and logarithmic derivative formulas.
There is no choice of an enumeration, a Hadamard polynomial or an order
of summation in the statements.
-/

@[expose] public section

noncomputable section

open Complex Complex.Hadamard Filter Topology

namespace riemannZeta

/-- The three non-zeta factors in ξ, with the apparent pole at the origin removed. -/
private def arch (z : ℂ) :=
  (z - 1) * exp (-(z / 2) * (Real.log Real.pi : ℂ)) * Gamma (z / 2 + 1)

private theorem arch_eq {z : ℂ} (h₀ : z ≠ 0) :
    arch z = z * (z - 1) * Gammaℝ z / 2 := by
  rw [arch, Gamma_add_one _ (div_ne_zero h₀ two_ne_zero), Gammaℝ_def,
    Complex.cpow_def_of_ne_zero (by exact_mod_cast Real.pi_ne_zero : (Real.pi : ℂ) ≠ 0),
    ofReal_log Real.pi_pos.le, neg_div, mul_comm (Complex.log (Real.pi : ℂ))]
  ring

private theorem xi_eq {z : ℂ} (h₀ : z ≠ 0) (h₁ : z ≠ 1) (hg : Gammaℝ z ≠ 0) :
    riemannXi z = arch z * riemannZeta z := by
  rw [riemannXi_eq_mul_completedRiemannZeta h₀ h₁, arch_eq h₀,
    completed_eq_mul_gamma hg]
  ring

private theorem arch_differentiable {z : ℂ} (hg : Gamma (z / 2 + 1) ≠ 0) :
    DifferentiableAt ℂ arch z := by
  have h : ∀ n : ℕ, z / 2 + 1 ≠ -n :=
    fun n he ↦ hg ((Gamma_eq_zero_iff _).mpr ⟨n, he⟩)
  exact DifferentiableAt.mul (by fun_prop)
    ((differentiableAt_Gamma _ h).comp z (by fun_prop : DifferentiableAt ℂ
      (fun w : ℂ ↦ w / 2 + 1) z))

/-- The multiplicity is unchanged by completion anywhere in the open strip. -/
theorem divisor_riemannXi_eq_order {z : ℂ} (hz : z.re ∈ Set.Ioo (0 : ℝ) 1) :
    MeromorphicOn.divisor riemannXi Set.univ z = order z := by
  have h₀ : z ≠ 0 := by rintro rfl; simp at hz
  have h₁ : z ≠ 1 := by rintro rfl; simp at hz
  have hn : arch z ≠ 0 := by
    rw [arch_eq h₀]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero h₀ (sub_ne_zero.mpr h₁))
      (Gammaℝ_ne_zero_of_re_pos hz.1)) two_ne_zero
  have hp : ∀ᶠ w : ℂ in 𝓝 z, 0 < w.re :=
    continuous_re.continuousAt.eventually (lt_mem_nhds hz.1)
  have ha : AnalyticAt ℂ arch z := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [hp] with w hw
    apply arch_differentiable
    exact Gamma_ne_zero_of_re_pos (by simp; linarith)
  have he : riemannXi =ᶠ[𝓝 z] arch * riemannZeta := by
    filter_upwards [hp, eventually_ne_nhds h₁] with w hw hw₁
    exact xi_eq (by rintro rfl; simp at hw) hw₁ (Gammaℝ_ne_zero_of_re_pos hw)
  rw [MeromorphicOn.divisor_apply (fun w _ ↦ (differentiable_riemannXi.analyticAt w).meromorphicAt)
    (Set.mem_univ z), meromorphicOrderAt_congr (he.filter_mono nhdsWithin_le_nhds),
    meromorphicOrderAt_mul_of_ne_zero ha hn]
  rfl

/-- The functional equation preserves multiplicity throughout the open strip. -/
theorem order_one_sub {z : ℂ} (hz : z.re ∈ Set.Ioo (0 : ℝ) 1) :
    order (1 - z) = order z := by
  have h : (1 - z).re ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [sub_re, one_re]; exact ⟨sub_pos.mpr hz.2, sub_lt_self _ hz.1⟩
  have ha : ∀ w ∈ Set.univ, MeromorphicAt riemannXi w :=
    fun w _ ↦ (differentiable_riemannXi.analyticAt w).meromorphicAt
  have hd : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := (hasDerivAt_id' z).const_sub 1
  have he := meromorphicOrderAt_comp_of_deriv_ne_zero (f := riemannXi)
    (g := fun w : ℂ ↦ 1 - w) (x := z) (by fun_prop) (by rw [hd.deriv]; norm_num)
  rw [show riemannXi ∘ (fun w : ℂ ↦ 1 - w) = riemannXi from funext riemannXi_one_sub] at he
  rw [← divisor_riemannXi_eq_order h, ← divisor_riemannXi_eq_order hz,
    MeromorphicOn.divisor_apply ha (Set.mem_univ _), MeromorphicOn.divisor_apply ha (Set.mem_univ _)]
  exact congrArg WithTop.untop₀ he.symm

@[simp] theorem NontrivialZero.order_reflect (ρ : NontrivialZero) :
    order ρ.reflect = order ρ := order_one_sub ρ.strip

theorem hasSum_order_of_hasSum_riemannXi {E : Type*} [AddCommGroup E]
    [TopologicalSpace E] [ContinuousAdd E] [RegularSpace E] {g : ℂ → E} {a : E}
    (h : HasSum (fun i : divisorZeroIndex₀ riemannXi Set.univ ↦ g (divisorZeroIndex₀_val i)) a) :
    HasSum (fun ρ : NontrivialZero ↦ order ρ • g ρ) a := by
  refine (hasSum_divisor_of_hasSum_zeroIndex differentiable_riemannXi
    (by simp [riemannXi_zero]) h).congr_fun fun ρ ↦ ?_
  rw [divisor_riemannXi_eq_order (NontrivialZero.strip ρ)]

theorem summable_order_mul_norm_inv_rpow {p : ℝ} (hp : 1 < p) :
    Summable (fun ρ : NontrivialZero ↦ (order ρ : ℝ) * ‖(ρ : ℂ)‖⁻¹ ^ p) := by
  have h := riemannXi_entireOfOrderAtMost_one.summable_norm_inv_rpow_divisorZeroIndex₀
    zero_le_one hp
  simpa only [zsmul_eq_mul] using (hasSum_order_of_hasSum_riemannXi
    (g := fun z : ℂ ↦ ‖z‖⁻¹ ^ p) h.hasSum).summable

/-- Comparison valid for any distance which dominates the height up to a
bounded error. In particular the shift can depend on the zero. -/
theorem summable_order_mul_inv_rpow {p R : ℝ} (hp : 1 < p) {d : NontrivialZero → ℝ}
    (hd : ∀ ρ : NontrivialZero, |(ρ : ℂ).im| ≤ R + d ρ) :
    Summable (fun ρ : NontrivialZero ↦ (order ρ : ℝ) * (d ρ)⁻¹ ^ p) := by
  refine Summable.of_norm_bounded_eventually
    ((summable_order_mul_norm_inv_rpow hp).mul_left (2 ^ p)) ?_
  rw [eventually_cofinite]
  refine (finite_height (1 + 2 * R)).subset ?_
  intro ρ hρ
  change |(ρ : ℂ).im| ≤ 1 + 2 * R
  by_contra! ht
  have hnorm : ‖(ρ : ℂ)‖ ≤ 2 * d ρ := by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    rw [abs_of_pos ρ.strip.1]
    linarith [ρ.strip.2, hd ρ]
  have h₀ := norm_pos_iff.mpr (ne_zero_of_zero ρ.zero)
  have hD : 0 < d ρ := by linarith
  have hord : 0 ≤ (order ρ : ℝ) := zero_le_one.trans ρ.one_le_order
  apply hρ
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_left_comm,
    ← Real.mul_rpow (by norm_num) (by positivity)]
  apply mul_le_mul_of_nonneg_left _ hord
  refine Real.rpow_le_rpow (by positivity) ?_ (zero_le_one.trans hp.le)
  rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hD h₀]
  linarith

theorem summable_order_mul_abs_im_sub_inv_rpow (s : ℂ) {p : ℝ} (hp : 1 < p) :
    Summable (fun ρ : NontrivialZero ↦ (order ρ : ℝ) * |(s - ρ).im|⁻¹ ^ p) := by
  apply summable_order_mul_inv_rpow (R := |s.im|) hp
  intro ρ
  rw [sub_im]
  simpa only [zero_sub, abs_neg] using abs_sub_le (0 : ℝ) s.im (ρ : ℂ).im

theorem summable_order_mul_norm_sub_inv_rpow (s : ℂ) {p : ℝ} (hp : 1 < p) :
    Summable (fun ρ : NontrivialZero ↦ (order ρ : ℝ) * ‖s - ρ‖⁻¹ ^ p) := by
  apply summable_order_mul_inv_rpow (R := ‖s‖) hp
  intro ρ
  exact (abs_im_le_norm _).trans (by simpa [dist_eq_norm] using dist_triangle (0 : ℂ) s (ρ : ℂ))

theorem summable_of_summable_order_mul {g : NontrivialZero → ℝ}
    (hg : Summable (fun ρ : NontrivialZero ↦ (order ρ : ℝ) * g ρ)) : Summable g := by
  refine Summable.of_norm_bounded hg.norm fun ρ ↦ ?_
  rw [norm_mul, Real.norm_eq_abs (order ρ : ℝ), abs_of_nonneg (zero_le_one.trans ρ.one_le_order)]
  exact le_mul_of_one_le_left (norm_nonneg _) ρ.one_le_order

theorem summable_abs_im_sub_inv_rpow (s : ℂ) {p : ℝ} (hp : 1 < p) :
    Summable (fun ρ : NontrivialZero ↦ |(s - ρ).im|⁻¹ ^ p) :=
  summable_of_summable_order_mul (summable_order_mul_abs_im_sub_inv_rpow s hp)

theorem summable_norm_sub_inv_rpow (s : ℂ) {p : ℝ} (hp : 1 < p) :
    Summable (fun ρ : NontrivialZero ↦ ‖s - ρ‖⁻¹ ^ p) :=
  summable_of_summable_order_mul (summable_order_mul_norm_sub_inv_rpow s hp)

/-- The genus-one logarithmic derivative with the actual zero orders. -/
theorem hasSum_riemannXi {s : ℂ} (hs : riemannXi s ≠ 0) :
    HasSum (fun ρ : NontrivialZero ↦
      (order ρ : ℂ) * (1 / (s - ρ) + 1 / (ρ : ℂ)))
      (logDeriv riemannXi s + completedRiemannZeta₀ 0) := by
  have h := riemannXi_entireOfOrderAtMost_one.hasSum_logDeriv
    (by simp [riemannXi_zero]) hs
  simpa only [zsmul_eq_mul, logDeriv_riemannXi_zero, sub_neg_eq_add] using
    hasSum_order_of_hasSum_riemannXi (g := fun ρ ↦ 1 / (s - ρ) + 1 / ρ) h

/-- Reflection cancels the constants before summing. This proof needs no
partition into pairs and works unchanged for a fixed point of reflection. -/
theorem hasSum_riemannXi_symmetric {s : ℂ} (hs : riemannXi s ≠ 0) :
    HasSum (fun ρ : NontrivialZero ↦
      (order ρ : ℂ) * (1 / (s - ρ) + 1 / (s - (1 - (ρ : ℂ)))))
      (2 * logDeriv riemannXi s) := by
  have h := (hasSum_riemannXi hs).sub (hasSum_riemannXi
    (s := 1 - s) (by rwa [riemannXi_one_sub]))
  rw [logDeriv_riemannXi_one_sub, add_sub_add_right_eq_sub, sub_neg_eq_add, ← two_mul] at h
  refine h.congr_fun fun ρ ↦ ?_
  rw [← mul_sub, add_sub_add_right_eq_sub,
    show 1 - s - (ρ : ℂ) = -(s - (1 - ρ)) by ring, div_neg, sub_neg_eq_add]

/-- An absolutely convergent sum over the critical strip. -/
theorem hasSum_order_div_mul_one_sub :
    HasSum (fun ρ : NontrivialZero ↦ (order ρ : ℂ) / ((ρ : ℂ) * (1 - ρ)))
      (2 * completedRiemannZeta₀ 0) := by
  have h := hasSum_riemannXi_symmetric (s := 1) (riemannXi_ne_zero_of_one_le_re le_rfl)
  have he := logDeriv_riemannXi_one_sub 0
  rw [sub_zero, logDeriv_riemannXi_zero, neg_neg] at he
  rw [he] at h
  refine h.congr_fun fun ρ ↦ ?_
  have h₀ := ne_zero_of_zero ρ.zero
  have h₁ := sub_ne_zero.mpr (ne_one_of_zero ρ.zero).symm
  rw [sub_sub_cancel]
  field_simp
  ring

private theorem xi_eq_of_ne_zero {s : ℂ} (hs : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    riemannXi s = arch s * riemannZeta s := by
  by_cases h : s = 0
  · subst s
    norm_num [riemannXi_zero, arch, riemannZeta_zero]
  refine xi_eq h hs fun hg ↦ hz ?_
  rw [riemannZeta_def_of_ne_zero h, hg, div_zero]

/-- Logarithmic derivative of the completion. Using Γ(s/2+1) makes the
formula valid even at zero. Nonvanishing of ζ rules out all gamma poles. -/
theorem logDeriv_riemannXi {s : ℂ} (hs : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    logDeriv riemannXi s =
      1 / (s - 1) - Real.log Real.pi / (2 : ℂ) +
        digamma (s / 2 + 1) / 2 + logDeriv riemannZeta s := by
  have hζ := differentiableAt_riemannZeta hs
  have he : riemannXi =ᶠ[𝓝 s] arch * riemannZeta := by
    filter_upwards [eventually_ne_nhds hs, hζ.continuousAt.eventually_ne hz] with w hw hw'
    exact xi_eq_of_ne_zero hw hw'
  have ha : arch s ≠ 0 := by
    intro h
    exact hz (riemannXi_eq_zero_iff.mp (by rw [he.eq_of_nhds, Pi.mul_apply, h, zero_mul])).2
  have hg : Gamma (s / 2 + 1) ≠ 0 := fun h ↦ ha (by simp [arch, h])
  rw [(logDeriv_congr_nhds he).eq_of_nhds,
    logDeriv_mul s ha hz (arch_differentiable hg) hζ]
  let p := fun z : ℂ ↦ z - 1
  let q := fun z : ℂ ↦ -(z / 2) * (Real.log Real.pi : ℂ)
  let r := fun z : ℂ ↦ z / 2 + 1
  have hp : p s ≠ 0 := sub_ne_zero.mpr hs
  have hq : (exp ∘ q) s ≠ 0 := exp_ne_zero _
  have hr : DifferentiableAt ℂ Gamma (r s) :=
    differentiableAt_Gamma _ fun n hn ↦ hg ((Gamma_eq_zero_iff _).mpr ⟨n, hn⟩)
  change logDeriv (p * (exp ∘ q) * (Gamma ∘ r)) s + _ = _
  rw [logDeriv_mul (f := p * (exp ∘ q)) (g := Gamma ∘ r) s (mul_ne_zero hp hq) hg (by unfold p q; fun_prop)
    (hr.comp s (by unfold r; fun_prop)),
    logDeriv_mul (f := p) (g := exp ∘ q) s hp hq (by unfold p; fun_prop) (by unfold q; fun_prop),
    logDeriv_comp (g := q) (x := s) (hasDerivAt_exp _).differentiableAt (by unfold q; fun_prop),
    logDeriv_comp (g := r) (x := s) hr (by unfold r; fun_prop)]
  simp [p, q, r, digamma_def, logDeriv_apply]
  ring

/-- Kadiri's partial fractions for ζ′/ζ, including convergence. The
hypotheses only exclude the pole and the zeros of ζ itself. -/
theorem hasSum_logDeriv {s : ℂ} (hs : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    HasSum (fun ρ : NontrivialZero ↦
      (order ρ : ℂ) * (1 / (s - ρ) + 1 / (ρ : ℂ)))
      (completedRiemannZeta₀ 0 + 1 / (s - 1) - Real.log Real.pi / (2 : ℂ) +
        digamma (s / 2 + 1) / 2 + logDeriv riemannZeta s) := by
  have h := hasSum_riemannXi (s := s) (fun he ↦ hz (riemannXi_eq_zero_iff.mp he).2)
  rw [logDeriv_riemannXi hs hz] at h
  convert h using 1
  ring

end riemannZeta
