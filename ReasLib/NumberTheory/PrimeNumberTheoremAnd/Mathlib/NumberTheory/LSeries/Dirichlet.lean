import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing

open Complex Filter Topology Set
open scoped ArithmeticFunction

/-- The logarithmic derivative of ζ as an ordinary sum of the von Mangoldt coefficients. -/
theorem LogDerivativeDirichlet (s : ℂ) (hs : 1 < s.re) :
    - deriv riemannZeta s / riemannZeta s = ∑' n, Λ n / (n : ℂ) ^ s := by
  rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
  dsimp [LSeries, LSeries.term]
  nth_rewrite 2 [Summable.tsum_eq_add_tsum_ite (b := 0) ?_]
  · simp
  · have := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
    dsimp [LSeriesSummable] at this
    convert! this; rename ℕ => n
    by_cases h : n = 0 <;> simp [LSeries.term, h]


namespace Complex

open ArithmeticFunction (vonMangoldt)
local notation "ζ" => riemannZeta
local notation "ζ'" => deriv riemannZeta

open scoped ComplexOrder in
/-- The norm of the logarithmic derivative is bounded by its value on any
real line farther left in the half-plane of absolute convergence. -/
theorem norm_riemannZeta_logDeriv_le_of_le_re
    (σ₀ σ₁ t : ℝ) (σ₀_gt_one : 1 < σ₀) (σ₀_lt_σ₁ : σ₀ ≤ σ₁) :
    ‖(- ζ' (σ₁ + t * I) / ζ (σ₁ + t * I))‖ ≤ ‖ζ' σ₀ / ζ σ₀‖ := by
  let s₁ := σ₁ + t * I
  have s₁_re_eq_sigma : s₁.re = σ₁ := by
    rw [add_re, ofReal_re, mul_I_re, ofReal_im]
    ring

  have s₀_re_eq_sigma : (↑σ₀ : ℂ).re = σ₀ := by
    rw [ofReal_re]

  let s₀ := σ₀

  have σ₁_gt_one : 1 < σ₁ := by exact lt_of_le_of_lt' σ₀_lt_σ₁ σ₀_gt_one
  have s₀_gt_one : 1 < (↑σ₀ : ℂ).re := by exact σ₀_gt_one

  have s₁_re_geq_one : 1 < s₁.re := by exact lt_of_lt_of_eq σ₁_gt_one (id (Eq.symm s₁_re_eq_sigma))
  rw [← (ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div s₁_re_geq_one)]
  unfold LSeries

  have summable_von_mangoldt_at_σ₀ : Summable (fun i ↦ LSeries.term (fun n ↦ ↑(Λ n)) σ₀ i) := by
    exact ArithmeticFunction.LSeriesSummable_vonMangoldt σ₀_gt_one

  have summable_re_von_mangoldt_at_σ₀ :
      Summable (fun i ↦ (LSeries.term (fun n ↦ ↑(Λ n)) σ₀ i).re) := by
    obtain ⟨_, h⟩ := summable_von_mangoldt_at_σ₀
    exact ⟨_, hasSum_re h⟩

  have summable_abs_value : Summable (fun i ↦ ‖LSeries.term (fun n ↦ ↑(Λ n)) s₁ i‖) := by
    rw [summable_norm_iff]
    exact ArithmeticFunction.LSeriesSummable_vonMangoldt s₁_re_geq_one
  apply le_trans <| norm_tsum_le_tsum_norm summable_abs_value
  rw [← norm_neg, ← neg_div, ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div s₀_gt_one]
  unfold LSeries
  rw [← re_eq_norm.mpr, re_tsum summable_von_mangoldt_at_σ₀]
  · apply Summable.tsum_mono summable_abs_value summable_re_von_mangoldt_at_σ₀
    intro n
    beta_reduce
    apply le_trans <| LSeries.norm_term_le_of_re_le_re (s := σ₀) _ _ _
    · rw [re_eq_norm.mpr]
      apply LSeries.term_nonneg
      exact_mod_cast ArithmeticFunction.vonMangoldt_nonneg
    · rwa [s₁_re_eq_sigma, s₀_re_eq_sigma]
  · apply tsum_nonneg
    intro n
    apply LSeries.term_nonneg
    exact_mod_cast ArithmeticFunction.vonMangoldt_nonneg

/-- A bounded pole-subtracted logarithmic derivative at `1` gives the
uniform bound `1 / (σ - 1) + C` on vertical lines with `σ > 1`. -/
theorem exists_riemannZeta_logDeriv_le_inv_add_of_residue
    (hres : ∃ U ∈ 𝓝 (1 : ℂ),
      BddAbove (norm ∘ (-(ζ' / ζ) - (fun s ↦ (s - 1)⁻¹)) '' (U \ {1}))) :
    ∃ C ≥ 0, ∀ σ t : ℝ, 1 < σ →
      ‖-ζ' (σ + t * I) / ζ (σ + t * I)‖ ≤ (σ - 1)⁻¹ + C := by
  obtain ⟨U, hU, hbdd⟩ := hres
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨C, hC, hbound⟩ := hbdd.exists_ge 0
  let b := 1 + r / 2
  have hb : 1 < b := by dsimp [b]; linarith
  refine ⟨(b - 1)⁻¹ + C, by positivity, fun σ t hσ ↦ ?_⟩
  let a := min σ b
  have ha : 1 < a := lt_min hσ hb
  have hab : a ≤ b := min_le_right ..
  have haU : (a : ℂ) ∈ U \ {1} := by
    refine Set.mem_sdiff_singleton.mpr ⟨hball ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, ← ofReal_one, ← ofReal_sub, norm_real,
        Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ha)]
      dsimp [b] at hab
      linarith
    · exact fun h ↦ ha.ne' (ofReal_eq_one.mp h)
  have hres_a := hbound _ (Set.mem_image_of_mem _ haU)
  simp only [Function.comp_apply, Pi.sub_apply, Pi.neg_apply, Pi.div_apply] at hres_a
  have hinv : ((a : ℂ) - 1)⁻¹ = ((a - 1)⁻¹ : ℝ) := by
    push_cast <;> rfl
  have hreal : ‖ζ' a / ζ a‖ ≤ (a - 1)⁻¹ + C := by
    calc
      ‖ζ' a / ζ a‖ = ‖(-ζ' a / ζ a - ((a : ℂ) - 1)⁻¹) + ((a : ℂ) - 1)⁻¹‖ := by
        rw [sub_add_cancel, neg_div, norm_neg]
      _ ≤ ‖-ζ' a / ζ a - ((a : ℂ) - 1)⁻¹‖ + ‖((a : ℂ) - 1)⁻¹‖ := norm_add_le _ _
      _ ≤ (a - 1)⁻¹ + C := by
        rw [hinv, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), ← hinv, neg_div]
        calc
          _ ≤ C + (a - 1)⁻¹ := add_le_add_left hres_a _
          _ = _ := add_comm _ _
  refine (norm_riemannZeta_logDeriv_le_of_le_re a σ t ha (min_le_left ..)).trans (hreal.trans ?_)
  by_cases hs : σ ≤ b
  · dsimp [a]
    rw [min_eq_left hs]
    linarith [show 0 ≤ (b - 1)⁻¹ from inv_nonneg.mpr (sub_nonneg.mpr hb.le)]
  · dsimp [a]
    rw [min_eq_right (le_of_not_ge hs)]
    linarith [show 0 ≤ (σ - 1)⁻¹ from inv_nonneg.mpr (sub_nonneg.mpr hσ.le)]

end Complex
