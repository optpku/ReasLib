/-
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Meromorphic.LogDeriv
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Residues at isolated singularities

We normalise the circle integral by 2πi. For a meromorphic germ, a finite
number of divided differences produces an analytic numerator over a simple
pole and the derivative of a function analytic off the centre. The derivative
integrates to zero on every enclosing contour. In particular the defining
circle integral is constant at all sufficiently small positive radii.
-/

@[expose] public section
noncomputable section

open Set Complex Metric Filter Topology

variable {f g : ℂ → ℂ} {p c : ℂ}

/-- Residue computed on positively oriented circles shrinking to the centre. -/
def residue (f : ℂ → ℂ) (p : ℂ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) fun r ↦ (2 * Real.pi * I)⁻¹ * ∮ z in C(p, r), f z

/-- Punctured germs, including different values at the centre, have identical residues. -/
theorem residue_congr (h : f =ᶠ[𝓝[≠] p] g) : residue f p = residue g p := by
  obtain ⟨δ, hδ, he⟩ := (nhdsWithin_hasBasis nhds_basis_closedBall _).eventually_iff.mp h
  unfold residue limUnder
  congr 1
  apply Filter.map_congr
  filter_upwards [Ioc_mem_nhdsGT hδ] with r hr
  refine congrArg (_ * ·) (circleIntegral.integral_congr hr.1.le ?_)
  intro z hz
  exact he ⟨closedBall_subset_closedBall hr.2 (sphere_subset_closedBall hz),
    fun hzp ↦ hr.1.ne' (by simpa [show z = p from hzp] using (mem_sphere.mp hz).symm)⟩

/-- Differentiating a single-valued primitive accounts for every principal
term except degree -1. -/
private theorem split_power (p : ℂ) (n : ℕ) (hg : AnalyticAt ℂ g p) :
    ∃ u G : ℂ → ℂ, AnalyticAt ℂ u p ∧ (∀ z, z ≠ p → AnalyticAt ℂ G z) ∧
      ∀ z, z ≠ p → g z / (z - p) ^ n = u z / (z - p) + deriv G z := by
  induction n generalizing g with
  | zero =>
    refine ⟨fun z ↦ (z - p) * g z, fun _ ↦ 0, by fun_prop, fun _ _ ↦ analyticAt_const, ?_⟩
    intro z hz
    simp [mul_comm _ (g z), sub_ne_zero.mpr hz]
  | succ n ih =>
    cases n with
    | zero =>
      exact ⟨g, fun _ ↦ 0, hg, fun _ _ ↦ analyticAt_const, fun _ _ ↦ by simp⟩
    | succ m =>
      have hs : AnalyticAt ℂ (dslope g p) p := by
        obtain ⟨q, hq⟩ := hg
        exact ⟨_, hq.has_fpower_series_dslope_fslope⟩
      obtain ⟨u, G, hu, hG, he⟩ := ih hs
      let P := fun z : ℂ ↦ -(g p / (m + 1 : ℂ)) / (z - p) ^ (m + 1)
      have hP (z : ℂ) (hz : z ≠ p) : AnalyticAt ℂ P z := by
        unfold P
        fun_prop (disch := exact pow_ne_zero _ (sub_ne_zero.mpr hz))
      refine ⟨u, fun z ↦ G z + P z, hu, fun z hz ↦ (hG z hz).add (hP z hz), ?_⟩
      intro z hz
      have hn : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      have hz' := sub_ne_zero.mpr hz
      have hder : deriv P z = g p / (z - p) ^ (m + 1 + 1) := by
        have hh := (hasDerivAt_const z (-(g p / (m + 1 : ℂ)))).fun_div
          (((hasDerivAt_id' z).sub_const p).fun_pow (m + 1)) (pow_ne_zero _ hz')
        unfold P
        rw [hh.deriv]
        push_cast
        simp only [pow_succ]
        field_simp
        simp
      rw [deriv_fun_add (hG _ hz).differentiableAt (hP _ hz).differentiableAt, hder,
        ← add_assoc, ← he z hz, pow_succ _ (m + 1)]
      have hds := sub_smul_dslope g p z
      rw [smul_eq_mul] at hds
      field_simp
      linear_combination -hds

theorem MeromorphicAt.exists_div_add_deriv (hf : MeromorphicAt f p) :
    ∃ u G : ℂ → ℂ, AnalyticAt ℂ u p ∧ (∀ z, z ≠ p → AnalyticAt ℂ G z) ∧
      f =ᶠ[𝓝[≠] p] fun z ↦ u z / (z - p) + deriv G z := by
  obtain ⟨n, hn⟩ := hf
  obtain ⟨u, G, hu, hG, he⟩ := split_power p n hn
  refine ⟨u, G, hu, hG, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [← he z hz, smul_eq_mul, mul_div_cancel_left₀ _ (pow_ne_zero n (sub_ne_zero.mpr hz))]

/-- Extract the coefficient of the remaining simple pole. -/
private theorem eventually_circle {u G : ℂ → ℂ} (hu : AnalyticAt ℂ u p)
    (hG : ∀ z, z ≠ p → AnalyticAt ℂ G z)
    (he : f =ᶠ[𝓝[≠] p] fun z ↦ u z / (z - p) + deriv G z) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), (2 * Real.pi * I)⁻¹ * (∮ z in C(p, r), f z) = u p := by
  obtain ⟨δ, hδ, hu'⟩ := nhds_basis_closedBall.eventually_iff.mp hu.eventually_analyticAt
  obtain ⟨ε, hε, he'⟩ := (nhdsWithin_hasBasis nhds_basis_closedBall _).eventually_iff.mp he
  filter_upwards [Ioc_mem_nhdsGT hδ, Ioc_mem_nhdsGT hε] with r hr hr'
  have hn (z : ℂ) (hz : z ∈ sphere p r) : z ≠ p :=
    fun hzp ↦ hr.1.ne' (by simpa [hzp] using (mem_sphere.mp hz).symm)
  have hc : AnalyticOnNhd ℂ u (closedBall p r) :=
    fun _ hz ↦ hu' (closedBall_subset_closedBall hr.2 hz)
  have hi : EqOn f (fun z ↦ (z - p)⁻¹ • u z + deriv G z) (sphere p r) := by
    intro z hz
    rw [he' ⟨closedBall_subset_closedBall hr'.2 (sphere_subset_closedBall hz), hn z hz⟩]
    simp only [smul_eq_mul, div_eq_inv_mul]
  have ha : ContinuousOn (fun z ↦ (z - p)⁻¹ • u z) (sphere p r) :=
    ((continuousOn_id.sub continuousOn_const).inv₀
      (fun z hz ↦ sub_ne_zero.mpr (hn z hz))).smul (hc.continuousOn.mono sphere_subset_closedBall)
  have hb : ContinuousOn (deriv G) (sphere p r) :=
    fun z hz ↦ (hG z (hn z hz)).deriv.continuousAt.continuousWithinAt
  have hg : (∮ z in C(p, r), deriv G z) = 0 :=
    circleIntegral.integral_eq_zero_of_hasDerivWithinAt hr.1.le fun z hz ↦
      (hG z (hn z hz)).differentiableAt.hasDerivAt.hasDerivWithinAt
  rw [circleIntegral.integral_congr hr.1.le hi,
    circleIntegral.integral_add (ha.circleIntegrable hr.1.le) (hb.circleIntegrable hr.1.le),
    hg, add_zero, circleIntegral_sub_center_inv_smul_of_differentiable_on_off_countable
      hr.1 countable_empty hc.continuousOn
      (fun z hz ↦ (hc z (ball_subset_closedBall hz.1)).differentiableAt),
    smul_eq_mul, inv_mul_cancel_left₀ (mul_ne_zero
      (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)]

theorem residue_eq_of_div_add_deriv {u G : ℂ → ℂ} (hu : AnalyticAt ℂ u p)
    (hG : ∀ z, z ≠ p → AnalyticAt ℂ G z)
    (he : f =ᶠ[𝓝[≠] p] fun z ↦ u z / (z - p) + deriv G z) :
    residue f p = u p :=
  (tendsto_const_nhds.congr' ((eventually_circle hu hG he).mono fun _ hr ↦ hr.symm)).limUnder_eq

theorem MeromorphicAt.eventually_circleIntegral (hf : MeromorphicAt f p) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), (2 * Real.pi * I)⁻¹ * (∮ z in C(p, r), f z) = residue f p := by
  obtain ⟨u, G, hu, hG, he⟩ := hf.exists_div_add_deriv
  rw [residue_eq_of_div_add_deriv hu hG he]
  exact eventually_circle hu hG he

/-- A primitive and an analytic remainder contribute nothing to the residue. -/
theorem MeromorphicAt.exists_residue_expansion (hf : MeromorphicAt f p) :
    ∃ g G : ℂ → ℂ, AnalyticAt ℂ g p ∧ (∀ z, z ≠ p → AnalyticAt ℂ G z) ∧
      f =ᶠ[𝓝[≠] p] fun z ↦ g z + (residue f p / (z - p) + deriv G z) := by
  obtain ⟨u, G, hu, hG, he⟩ := hf.exists_div_add_deriv
  rw [residue_eq_of_div_add_deriv hu hG he]
  obtain ⟨q, hq⟩ := hu
  refine ⟨dslope u p, G, ⟨_, hq.has_fpower_series_dslope_fslope⟩, hG, ?_⟩
  filter_upwards [he, self_mem_nhdsWithin] with z hz hzp
  have h := sub_smul_dslope u p z
  rw [smul_eq_mul] at h
  rw [hz, ← add_assoc, add_left_inj]
  have hn := sub_ne_zero.mpr (show z ≠ p from hzp)
  field_simp
  linear_combination -h

/-- Subtracting a function regular at the centre does not change the residue. -/
theorem MeromorphicAt.residue_sub_analytic (hf : MeromorphicAt f p) (hg : AnalyticAt ℂ g p) :
    residue (f - g) p = residue f p := by
  obtain ⟨u, G, hu, hG, he⟩ := hf.exists_div_add_deriv
  let v := fun z ↦ u z - (z - p) * g z
  have hv : AnalyticAt ℂ v p := by unfold v; fun_prop
  rw [residue_eq_of_div_add_deriv hu hG he, residue_eq_of_div_add_deriv hv hG]
  · simp [v]
  filter_upwards [he, self_mem_nhdsWithin] with z hz hzp
  have hn := sub_ne_zero.mpr (show z ≠ p from hzp)
  simp only [v, Pi.sub_apply, hz]
  field_simp
  ring

/-- The usual simple-pole limit follows from the circle definition whenever
the product has a finite limit. -/
theorem MeromorphicAt.residue_eq_of_tendsto (hf : MeromorphicAt f p)
    (h : Tendsto (fun z ↦ (z - p) * f z) (𝓝[≠] p) (𝓝 c)) :
    residue f p = c := by
  have hm : MeromorphicAt (fun z ↦ (z - p) * f z) p := by fun_prop
  obtain ⟨u, hu, he⟩ := hm.meromorphicOrderAt_nonneg_iff.mp
    ((tendsto_nhds_iff_meromorphicOrderAt_nonneg hm).mp ⟨c, h⟩)
  refine (residue_eq_of_div_add_deriv (f := f) (G := fun _ ↦ 0) hu
    (fun _ _ ↦ analyticAt_const) ?_).trans
      (tendsto_nhds_unique hu.continuousAt.continuousWithinAt.tendsto (h.congr' he))
  filter_upwards [he, self_mem_nhdsWithin] with z hz hzp
  rw [← hz, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hzp)]
  simp

theorem MeromorphicAt.residue_eq_zero (hf : MeromorphicAt f p) (ho : 0 ≤ meromorphicOrderAt f p) :
    residue f p = 0 := by
  obtain ⟨c, hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg hf ho
  apply hf.residue_eq_of_tendsto
  have hsub : Tendsto (fun z : ℂ ↦ z - p) (𝓝[≠] p) (𝓝 0) :=
    tendsto_sub_nhds_zero_iff.mpr (tendsto_id.mono_left nhdsWithin_le_nhds)
  simpa using hsub.mul hc

/-- Weighted order formula at both poles and zeros. -/
theorem MeromorphicAt.residue_logDeriv_mul (hf : MeromorphicAt f p) {m : ℤ}
    (hm : meromorphicOrderAt f p = m) (hg : AnalyticAt ℂ g p) :
    residue (fun z ↦ _root_.logDeriv f z * g z) p = (m : ℂ) * g p := by
  apply (hf.logDeriv.mul hg.meromorphicAt).residue_eq_of_tendsto
  exact ((hf.tendsto_sub_mul_logDeriv hm).mul hg.continuousAt.continuousWithinAt.tendsto).congr
    fun z ↦ mul_assoc _ _ _

theorem MeromorphicAt.residue_logDeriv (hf : MeromorphicAt f p) {m : ℤ}
    (hm : meromorphicOrderAt f p = m) :
    residue (_root_.logDeriv f) p = m :=
  hf.logDeriv.residue_eq_of_tendsto (hf.tendsto_sub_mul_logDeriv hm)

/-- Sum of residues on a set. All points of nonnegative order contribute zero. -/
def sumResiduesIn (f : ℂ → ℂ) (S : Set ℂ) : ℂ := ∑' p : S, residue f p

theorem sumResiduesIn_eq_finset_of_finite {S : Set ℂ} (hs : S.Finite) :
    sumResiduesIn f S = ∑ p ∈ hs.toFinset, residue f p := by
  let t := hs.toFinset
  change (∑' p : S, residue f p) = ∑ p ∈ t, residue f p
  have he : S = (t : Set ℂ) := hs.coe_toFinset.symm
  rw [he, tsum_fintype, ← Finset.sum_coe_sort t]
  rfl
