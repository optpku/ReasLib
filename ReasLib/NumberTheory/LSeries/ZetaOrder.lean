/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.NumberTheory.LSeries.ZetaZeros
public import ReasLib.Analysis.Meromorphic.FiniteZeros
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.Analysis.Meromorphic.RCLike
public import Mathlib.Analysis.Meromorphic.Divisor

/-!
# The pole and multiplicities of Riemann zeta

Removing the pole at one gives an entire function with exactly the same
zeros. This gives a common normalization for divisor estimates and for
logarithmic derivatives. Both natural and integer multiplicities are used
in explicit formulas.
-/

@[expose] public section

noncomputable section

open Complex Filter Topology

theorem riemannZeta₁_eq_mul {s : ℂ} (hs : s ≠ 1) :
    riemannZeta₁ s = (s - 1) * riemannZeta s := by
  rw [riemannZeta_eq_inv_sub_mul hs, mul_inv_cancel_left₀ (sub_ne_zero.mpr hs)]

theorem riemannZeta₁_eventuallyEq_mul {s : ℂ} (hs : s ≠ 1) :
    riemannZeta₁ =ᶠ[𝓝 s] fun w ↦ (w - 1) * riemannZeta w := by
  filter_upwards [eventually_ne_nhds hs] with w hw
  exact riemannZeta₁_eq_mul hw

theorem riemannZeta₁_eq_zero_iff {s : ℂ} : riemannZeta₁ s = 0 ↔ riemannZeta s = 0 := by
  by_cases hs : s = 1
  · simp [hs, riemannZeta_one_ne_zero]
  simp [riemannZeta₁_eq_mul hs, hs, sub_eq_zero, mul_eq_zero]

namespace riemannZeta

/-- Removing the pole subtracts its principal part from the logarithmic
derivative. This identity works on any zero-free set away from one. -/
theorem logDeriv_eq_regularized_sub {s : ℂ} (hs : s ≠ 1) (hn : riemannZeta s ≠ 0) :
    logDeriv riemannZeta s = logDeriv riemannZeta₁ s - (s - 1)⁻¹ := by
  have hd : HasDerivAt (fun z : ℂ ↦ z - 1) 1 s := (hasDerivAt_id' s).sub_const _
  rw [(logDeriv_congr_nhds (riemannZeta₁_eventuallyEq_mul hs)).eq_of_nhds,
    logDeriv_fun_mul (f := fun z ↦ z - 1) (g := riemannZeta) s
      (sub_ne_zero.mpr hs) hn hd.differentiableAt (differentiableAt_riemannZeta hs),
    logDeriv_apply (fun z ↦ z - 1), hd.deriv, one_div, add_sub_cancel_left]

/-- At the pole the field-valued function has an assigned value. Its
reciprocal is still bounded on every compact set avoiding the zeros. -/
theorem exists_norm_inv_bound_on_compact {K : Set ℂ} (hK : IsCompact K)
    (h : ∀ s ∈ K, riemannZeta s ≠ 0) :
    ∃ C : ℝ, ∀ s ∈ K, ‖(riemannZeta s)⁻¹‖ ≤ C := by
  have hc : ContinuousOn (fun z ↦ (z - 1) / riemannZeta₁ z) K :=
    (continuous_id.sub continuous_const).continuousOn.div differentiable_riemannZeta₁.continuous.continuousOn
      fun z hz ↦ mt riemannZeta₁_eq_zero_iff.mp (h z hz)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨max C ‖(riemannZeta 1)⁻¹‖, fun s hs ↦ ?_⟩
  by_cases he : s = 1
  · subst s; exact le_max_right ..
  have hu : (s - 1) / riemannZeta₁ s = (riemannZeta s)⁻¹ := by
    rw [riemannZeta₁_eq_mul he, div_mul_eq_div_div, div_self (sub_ne_zero.mpr he), one_div]
  rw [← hu]
  exact (hC s hs).trans (le_max_left ..)

/-- Uniform control on a compact zero-free set, allowing the set to contain
the pole. The coefficient of the reciprocal distance is exactly one. -/
theorem exists_logDeriv_bound_on_compact {K : Set ℂ} (hK : IsCompact K)
    (h : ∀ s ∈ K, riemannZeta s ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ K, s ≠ 1 →
      ‖logDeriv riemannZeta s‖ ≤ ‖s - 1‖⁻¹ + C := by
  have hc : ContinuousOn (logDeriv riemannZeta₁) K := by
    intro s hs
    have ha := differentiable_riemannZeta₁.analyticAt s
    exact (ha.deriv.div ha (mt riemannZeta₁_eq_zero_iff.mp (h s hs))).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨max C 0, le_max_right .., fun s hs hn ↦ ?_⟩
  rw [logDeriv_eq_regularized_sub hn (h s hs), add_comm]
  exact norm_sub_le_of_le ((hC s hs).trans (le_max_left ..)) (norm_inv _).le

theorem meromorphic : Meromorphic riemannZeta := by
  intro z
  by_cases h : z = 1
  · subst z
    have hs : MeromorphicAt (fun w : ℂ ↦ w - 1) 1 :=
      (analyticAt_id.sub analyticAt_const).meromorphicAt
    refine ((differentiable_riemannZeta₁.analyticAt 1).meromorphicAt.div hs).congr ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hne := Set.mem_compl_singleton_iff.mp hw
    simp [Pi.div_apply, riemannZeta₁_eq_mul hne, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hne)]
  exact (analyticOn_riemannZeta z h).meromorphicAt

/-- Zeta has finite order everywhere, including at its pole. -/
theorem meromorphicOrderAt_ne_top (s : ℂ) : meromorphicOrderAt riemannZeta s ≠ ⊤ := by
  refine meromorphic.exists_meromorphicOrderAt_ne_top_iff_forall.mp ⟨0, ?_⟩ s
  have h := analyticOn_riemannZeta 0 (by simp)
  rw [h.meromorphicOrderAt_eq, h.analyticOrderAt_eq_zero.mpr (by norm_num [riemannZeta_zero])]
  simp

/-- The Riemann zeta function has a simple pole at `s = 1`. -/
theorem meromorphicOrderAt_one : meromorphicOrderAt riemannZeta 1 = (-1 : ℤ) := by
  have hsub : MeromorphicAt (fun s : ℂ ↦ s - 1) 1 :=
    (analyticAt_id.sub analyticAt_const).meromorphicAt
  have h0 : meromorphicOrderAt ((fun s : ℂ ↦ s - 1) * riemannZeta) 1 = 0 :=
    (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero
      (hsub.mul (meromorphic 1))).1 ⟨1, one_ne_zero, riemannZeta_residue_one⟩
  rw [meromorphicOrderAt_mul hsub (meromorphic 1),
    meromorphicOrderAt_id_sub_const] at h0
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 (meromorphicOrderAt_ne_top 1)
  rw [← hn] at h0 ⊢
  have hni : (1 : ℤ) + n = 0 := by exact_mod_cast h0
  norm_cast
  omega

theorem eventually_ne_zero (s : ℂ) : ∀ᶠ z in 𝓝[≠] s, riemannZeta z ≠ 0 :=
  (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (meromorphic s)).mp
    (meromorphicOrderAt_ne_top s)

theorem analyticOrderAt_ne_top {s : ℂ} (hs : s ≠ 1) : analyticOrderAt riemannZeta s ≠ ⊤ := by
  have h := meromorphicOrderAt_ne_top s
  rwa [(analyticOn_riemannZeta s hs).meromorphicOrderAt_eq, Ne, ENat.map_eq_top_iff] at h

theorem finite_zeroes_inter {K : Set ℂ} (hK : IsCompact K) : (K ∩ zeroes).Finite :=
  (show MeromorphicOn riemannZeta K from fun z _ ↦ meromorphic z).finite_zeroes hK
    (fun z _ ↦ meromorphicOrderAt_ne_top z)

/-- Finiteness in a compact box and nonvanishing on the one-line give a
zero-free strip of positive width at every bounded height. -/
theorem exists_zero_free_box (T : ℝ) :
    ∃ σ < (1 : ℝ), ∀ z : ℂ, |z.im| ≤ T → σ ≤ z.re → riemannZeta z ≠ 0 := by
  let K := Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (-T) T
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hc := (finite_zeroes_inter hK).isCompact
  by_cases he : (K ∩ zeroes).Nonempty
  · obtain ⟨w, hw, hmax⟩ := hc.exists_isMaxOn he continuous_re.continuousOn
    obtain ⟨σ, hwσ, hσ⟩ := exists_between (re_lt_one_of_zero hw.2)
    refine ⟨σ, hσ, fun z ht hz h ↦ hwσ.not_ge (hz.trans (hmax ?_))⟩
    exact ⟨⟨⟨(mem_reProdIm.mp hw.1).1.1.trans (hwσ.le.trans hz), (re_lt_one_of_zero h).le⟩,
      abs_le.mp ht⟩, h⟩
  exact ⟨0, zero_lt_one, fun z ht hz h ↦
    he ⟨z, ⟨⟨hz, (re_lt_one_of_zero h).le⟩, abs_le.mp ht⟩, h⟩⟩

/-- Integer multiplicity, with value −1 at the pole. -/
def order (s : ℂ) : ℤ := (meromorphicOrderAt riemannZeta s).untopD 0

theorem order_eq_analyticOrderAt {s : ℂ} (hs : s ≠ 1) :
    order s = ((analyticOrderAt riemannZeta s).toNat : ℤ) := by
  unfold order
  rw [(analyticOn_riemannZeta s hs).meromorphicOrderAt_eq,
    ← ENat.natCast_toNat (analyticOrderAt_ne_top hs), ENat.map_natCast, WithTop.untopD_coe]
  simp

theorem order_nonneg {s : ℂ} (hs : s ≠ 1) : 0 ≤ order s := by
  rw [order_eq_analyticOrderAt hs]
  exact Int.natCast_nonneg _

theorem one_le_analyticOrderAt_toNat_of_zero {s : ℂ} (hs : riemannZeta s = 0) :
    1 ≤ (analyticOrderAt riemannZeta s).toNat :=
  (analyticOn_riemannZeta s (ne_one_of_zero hs)).one_le_analyticOrderAt_toNat hs
    (analyticOrderAt_ne_top (ne_one_of_zero hs))

theorem one_le_order_of_zero {s : ℂ} (hs : riemannZeta s = 0) : 1 ≤ order s := by
  rw [order_eq_analyticOrderAt (ne_one_of_zero hs)]
  exact_mod_cast one_le_analyticOrderAt_toNat_of_zero hs

/-- The order of the regularization is the nonnegative part of the meromorphic
multiplicity, including the removed pole. -/
theorem analyticOrderAt_regularized (s : ℂ) :
    analyticOrderAt riemannZeta₁ s = (order s).toNat := by
  by_cases h : s = 1
  · subst s
    rw [(differentiable_riemannZeta₁.analyticAt 1).analyticOrderAt_eq_zero.mpr (by simp),
      order, meromorphicOrderAt_one]
    rfl
  · have hd : AnalyticAt ℂ (fun w : ℂ ↦ w - 1) s := analyticAt_id.sub analyticAt_const
    rw [analyticOrderAt_congr (riemannZeta₁_eventuallyEq_mul h)]
    change analyticOrderAt ((fun w : ℂ ↦ w - 1) * riemannZeta) s = _
    rw [analyticOrderAt_mul hd (analyticOn_riemannZeta s h),
      hd.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr h), zero_add, order_eq_analyticOrderAt h,
      Int.toNat_natCast, ENat.natCast_toNat (analyticOrderAt_ne_top h)]

/-- Removing the pole preserves all other multiplicities. -/
theorem divisor_regularized_eq_order {s : ℂ} (hs : s ≠ 1) :
    MeromorphicOn.divisor riemannZeta₁ Set.univ s = order s := by
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply
    (f := riemannZeta₁) (fun x _ ↦ differentiable_riemannZeta₁.analyticAt x) (Set.mem_univ s),
    analyticOrderAt_regularized, ENat.map_natCast]
  simpa using Int.toNat_of_nonneg (order_nonneg hs)

end riemannZeta
