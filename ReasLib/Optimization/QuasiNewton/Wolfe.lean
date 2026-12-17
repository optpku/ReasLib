/-
Released under Apache 2.0 license as described in the file LICENSE.
Mathematical reference: W. Sun and Y.-X. Yuan, Optimization Theory and Methods:
Nonlinear Programming, Theorem 5.4.8, equations (5.4.30)–(5.4.37).
-/

module

public import ReasLib.Optimization.QuasiNewton.ScaledSecant
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Eventual acceptance of the unit quasi-Newton step

A relative residual estimate on the trial direction and strict differentiability
of the gradient give both Wolfe inequalities at the unit step. The decision
to try a unit step first belongs to the line-search rule.
-/

public section

open Filter Topology

namespace QuasiNewton

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Control both directional Taylor remainders with one uniform linearization
bound along the trial segment. -/
theorem directional_taylor_bounds
    {f : E → ℝ} {F : E → E} {A : E →L[ℝ] E} {x d : E} {ε : ℝ}
    (hε : 0 < ε)
    (hgrad : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasGradientAt f (F (x + t • d)) (x + t • d))
    (hlin : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖F (x + t • d) - F x - A (t • d)‖ ≤ ε * ‖t • d‖) :
    f (x + d) - f x ≤ inner ℝ (F x) d + inner ℝ d (A d) / 2 + ε * ‖d‖ ^ 2 ∧
    inner ℝ (F x) d + inner ℝ d (A d) - ε * ‖d‖ ^ 2 ≤ inner ℝ (F (x + d)) d := by
  let q := inner ℝ d (A d)
  let g := fun t : ℝ ↦ f (x + t • d) - t * inner ℝ (F x) d - t ^ 2 * (q / 2)
  let r := fun t : ℝ ↦ inner ℝ (F (x + t • d)) d - inner ℝ (F x) d - t * q
  have hder (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt g (r t) t := by
    have hray : HasDerivAt (fun s : ℝ ↦ x + s • d) d t := by
      simpa using ((hasDerivAt_id' t).smul_const d).const_add x
    have hf : HasDerivAt (fun s : ℝ ↦ f (x + s • d)) (inner ℝ (F (x + t • d)) d) t :=
      by
        change HasDerivAt (f ∘ fun s : ℝ ↦ x + s • d) _ t
        exact (hgrad t ht).hasFDerivAt.comp_hasDerivAt t hray
    convert! (hf.sub ((hasDerivAt_id' t).mul_const (inner ℝ (F x) d))).sub
      (((hasDerivAt_id' t).pow 2).mul_const (q / 2)) using 1
    dsimp [r]
    ring
  have hr (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : |r t| ≤ ε * ‖d‖ ^ 2 := by
    have ht' : ‖t • d‖ ≤ ‖d‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    have he : r t = inner ℝ (F (x + t • d) - F x - A (t • d)) d := by
      rw [inner_sub_left, inner_sub_left, map_smul, real_inner_smul_left,
        real_inner_comm d (A d)]

    rw [he, sq, ← mul_assoc]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right ((hlin t ht).trans
        (mul_le_mul_of_nonneg_left ht' hε.le)) (norm_nonneg d))
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope g r zero_lt_one
    (fun s hs ↦ (hder s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hder s (Set.Ioo_subset_Icc_self hs))
  constructor
  · have hu := (abs_le.mp (hr t (Set.Ioo_subset_Icc_self ht))).2
    rw [he] at hu
    simp only [g, q, sub_zero, one_smul, zero_smul, add_zero, one_pow, zero_pow (by decide : 2 ≠ 0),
      one_mul, zero_mul, div_one] at hu
    linarith only [hu]
  · have hl := (abs_le.mp (hr 1 (Set.right_mem_Icc.mpr zero_le_one))).1
    simp only [r, q, one_smul, one_mul] at hl
    linarith only [hl]

/-- A vanishing relative residual implies the trial directions converge to zero. -/
theorem tendsto_zero_of_relative_residual
    {g d : ℕ → E} {A : E →L[ℝ] E} {c : ℝ} (hc : 0 < c)
    (hA : ∀ v : E, c * ‖v‖ ≤ ‖A v‖)
    (hg : Tendsto g atTop (𝓝 0))
    (hr : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ‖g k + A (d k)‖ ≤ ε * ‖d k‖) :
    Tendsto d atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hb : Tendsto (fun k ↦ ‖g k‖ / (c / 2)) atTop (𝓝 0) := by
    simpa using! hg.norm.div_const (c / 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [hr (c / 2) (half_pos hc)] with k hk
  rw [le_div_iff₀ (half_pos hc)]
  have htri : ‖A (d k)‖ ≤ ‖g k + A (d k)‖ + ‖g k‖ := by
    simpa only [add_sub_cancel_left] using norm_sub_le (g k + A (d k)) (g k)
  linarith only [hA (d k), htri, hk]

/-- The unit step satisfies sufficient decrease and curvature eventually for
every fixed pair of Wolfe parameters with Armijo constant less than one half. -/
theorem eventually_wolfe_unit_step
    {f : E → ℝ} {F : E → E} {A : E →L[ℝ] E} {z : E} {x d : ℕ → E}
    {ρ σ c : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 2) (hσ : 0 < σ) (hσ' : σ < 1)
    (hc : 0 < c) (hA : ∀ u : E, c * ‖u‖ ^ 2 ≤ inner ℝ u (A u))
    (hgrad : ∀ᶠ y in 𝓝 z, HasGradientAt f (F y) y)
    (hF : HasStrictFDerivAt F A z) (hz : F z = 0)
    (hx : Tendsto x atTop (𝓝 z))
    (hr : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ‖F (x k) + A (d k)‖ ≤ ε * ‖d k‖) :
    ∀ᶠ k in atTop, f (x k + d k) ≤ f (x k) + ρ * inner ℝ (F (x k)) (d k) ∧
      σ * inner ℝ (F (x k)) (d k) ≤ inner ℝ (F (x k + d k)) (d k) := by
  let ε := min (1 / 2 - ρ) σ * c / 2
  have hε : 0 < ε := div_pos (mul_pos (lt_min (sub_pos.mpr hρ') hσ) hc) two_pos
  have hg : Tendsto (fun k ↦ F (x k)) atTop (𝓝 0) := by
    simpa only [hz] using! hF.hasFDerivAt.continuousAt.tendsto.comp hx
  have hd := tendsto_zero_of_relative_residual hc (lower_bound_of_quadratic hA) hg hr
  have hxd : Tendsto (fun k ↦ x k + d k) atTop (𝓝 z) := by simpa using! hx.add hd
  obtain ⟨u, hu, v, hv, hloc⟩ := mem_nhds_prod_iff.mp (hF.isLittleO.def hε)
  obtain ⟨r, hrpos, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hu hgrad)
  filter_upwards [hx.eventually (Metric.ball_mem_nhds z hrpos),
    hxd.eventually (Metric.ball_mem_nhds z hrpos), hx.eventually hv, hr ε hε] with k hk hk' hkv herr
  have hseg (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      x k + t • d k ∈ u ∧ HasGradientAt f (F (x k + t • d k)) (x k + t • d k) := by
    apply hball
    have hh := convex_ball z r hk hk' (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    simpa only [sub_smul, one_smul, smul_add, ← add_assoc, sub_add_cancel] using hh
  obtain ⟨hdec, hcur⟩ := directional_taylor_bounds (x := x k) (d := d k) (A := A)
    hε (fun t ht ↦ (hseg t ht).2) (by
      intro t ht
      have hp := hloc (show (x k + t • d k, x k) ∈ u ×ˢ v from ⟨(hseg t ht).1, hkv⟩)
      change ‖F (x k + t • d k) - F (x k) - A (x k + t • d k - x k)‖ ≤
        ε * ‖x k + t • d k - x k‖ at hp
      simpa only [add_sub_cancel_left] using hp)
  have hdir : |inner ℝ (F (x k)) (d k) + inner ℝ (d k) (A (d k))| ≤ ε * ‖d k‖ ^ 2 := by
    rw [real_inner_comm (A (d k)) (d k), ← inner_add_left, sq, ← mul_assoc]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right herr (norm_nonneg _))
  have hsmall (a : ℝ) (ha : min (1 / 2 - ρ) σ ≤ a) :
      2 * (ε * ‖d k‖ ^ 2) ≤ a * inner ℝ (d k) (A (d k)) := by
    have h1 := mul_le_mul_of_nonneg_right ha (mul_nonneg hc.le (sq_nonneg ‖d k‖))
    have h2 := mul_le_mul_of_nonneg_left (hA (d k))
      ((le_min (sub_nonneg.mpr hρ'.le) hσ.le).trans ha)
    unfold ε
    linarith only [h1, h2]
  have hnonneg := mul_nonneg hε.le (sq_nonneg ‖d k‖)
  constructor
  · have hmul := mul_le_mul_of_nonneg_left (abs_le.mp hdir).2
      (sub_nonneg.mpr (show ρ ≤ 1 by linarith only [hρ']))
    linarith only [hdec, hmul, hsmall _ (min_le_left _ _), mul_nonneg hρ.le hnonneg]
  · have hmul := mul_le_mul_of_nonneg_left (abs_le.mp hdir).1 (sub_nonneg.mpr hσ'.le)
    linarith only [hcur, hmul, hsmall _ (min_le_right _ _), mul_nonneg hσ.le hnonneg]

end QuasiNewton
