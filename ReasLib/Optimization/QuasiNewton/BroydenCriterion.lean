/-
Released under Apache 2.0 license as described in the file LICENSE.
Mathematical reference: W. Sun and Y.-X. Yuan, Optimization Theory and Methods,
Nonlinear Programming, §5.4.7.
-/

module

public import ReasLib.Optimization.QuasiNewton.BroydenSecants
public import ReasLib.Optimization.QuasiNewton.BroydenConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global and local criteria for restricted Broyden runs

The hypothesis on good directions is a relative decrease bound along
steps where the scaled angle quotient is bounded. It can be checked
with either exact or Wolfe line search.
-/

public section

open Filter Topology
open scoped RealInnerProductSpace

namespace QuasiNewton.Broyden

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Common part of both the original and scaled recurrences. -/
structure Estimates (θ V : ℝ) (Φ p d : ℕ → ℝ) (P Y : ℕ → E) : Prop where
  theta : θ ∈ Set.Ico (0 : ℝ) 1
  bound_pos : 0 < V
  factor_pos : ∀ k, 0 < p k
  secant_pos : ∀ k, 0 < d k
  bound : ∀ k, ‖Y k‖ ^ 2 / d k ≤ V
  nonneg : ∀ k, 0 ≤ Φ k
  step : ∀ k, Φ (k + 1) - Φ k ≤
    ‖Y k‖ ^ 2 / d k - ‖P k‖ ^ 2 / p k +
      θ * (‖P k - (p k / d k) • Y k‖ ^ 2 / p k) + Real.log (p k / d k)

/-- Relative contraction for every fixed upper bound on the angle quotient. -/
@[expose] def Decreases (p d : ℕ → ℝ) (P : ℕ → E) (g : ℕ → ℝ) : Prop :=
  ∀ K : ℝ, 0 < K → ∃ C : ℝ, 0 ≤ C ∧ ∀ k,
    ‖P k‖ ^ 2 / p k ≤ K * (p k / d k) → g k ≤ C * (g k - g (k + 1))

variable {θ V : ℝ} {Φ p d g : ℕ → ℝ} {P Y : ℕ → E}

theorem Estimates.global_convergence (h : Estimates θ V Φ p d P Y)
    (hg : ∀ k, 0 ≤ g k) (hd : ∀ k, g (k + 1) ≤ g k) (hc : Decreases p d P g) :
    Tendsto g atTop (𝓝 0) := by
  obtain ⟨K,hK,hgood⟩ := global_bound h.theta.1 h.theta.2 h.bound_pos
  obtain ⟨C,_,hC⟩ := hc K hK
  refine gap_zero (C := C) h.nonneg hg hd (fun k hk => hC k ?_)
  have hp := h.factor_pos k
  have hy := h.secant_pos k
  exact hgood (div_pos hp hy) (div_nonneg (sq_nonneg _) hy.le) (h.bound k)
    (div_nonneg (sq_nonneg _) hp.le) (global_cross (P k) (Y k) hp hy) (hk.trans (h.step k))

/-- The bound for small errors uses the exact orthogonality
of the correction to the scaled step. -/
private theorem near_solution {P Y S : E} {p d e : ℝ}
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hp : 0 < p) (hd : 0 < d) (hV : 0 < V)
    (hP : ⟪S,P⟫ = p) (hY : ⟪S,Y⟫ = d) (hv : ‖Y‖ ^ 2 / d ≤ V)
    (he : 0 ≤ e) (he' : e ≤ 1)
    (hu : ‖Y - S‖ ^ 2 / d ≤ e ^ 2) :
    let η := (Real.sqrt V + 2 / (1 - θ)) * e
    let r := p / d
    let w := ‖P - r • Y‖ ^ 2 / p
    let z := ‖P‖ ^ 2 / p
    let v := ‖Y‖ ^ 2 / d
    η ≤ 1 / 8 → v - z + θ * w + Real.log r ≤ 5 * η - loss θ r w ∧
      (loss θ r w ≤ 1 / 8 → z ≤ (3 + 2 / (1 - θ)) * r) := by
  intro η r w z v hsmall
  have hδ : 0 < 1 - θ := sub_pos.mpr hθ.2
  have hr : 0 < r := div_pos hp hd
  have hw : 0 ≤ w := div_nonneg (sq_nonneg _) hp.le
  refine local_bound hθ.1 hθ.2 hr hw (by unfold η; positivity) hsmall ?_ ?_
  · have ha : |v - 1| ≤ Real.sqrt V * e := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [sq_abs, mul_pow, Real.sq_sqrt hV.le, mul_comm V]
      exact (value_error_sq Y S hd hY).trans
        (mul_le_mul hu hv (div_nonneg (sq_nonneg _) hd.le) (sq_nonneg _))
    exact ha.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) he)
  · refine (local_cross P Y S hp hd hP hY).trans ?_
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) hw)
    have hu' : ‖Y-S‖ ^ 2 / d ≤ (1-θ)/2 * η := by
      calc
        _ ≤ e := hu.trans (by nlinarith only [he, he'])
        _ = (1-θ)/2 * (2 / (1 - θ) * e) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Real.sqrt_nonneg _)) he)
          (by positivity)
    exact (mul_le_mul_of_nonneg_left hu' hr.le).trans_eq (by unfold r; ring)

/-- In a scaling in which the normalized secant error is controlled by
the square root of the objective gap, the normalized Hessian error along
the steps tends to zero. -/
theorem Estimates.local_convergence (h : Estimates θ V Φ p d P Y)
    {S : ℕ → E} (hP : ∀ k, ⟪S k,P k⟫ = p k) (hY : ∀ k, ⟪S k,Y k⟫ = d k)
    (hg : ∀ k, 0 ≤ g k) (hd : ∀ k, g (k + 1) ≤ g k)
    (hc : Decreases p d P g)
    {A : ℝ} (hA : 0 ≤ A) (hu : ∀ k, ‖Y k - S k‖ ^ 2 / d k ≤ A * g k) :
    Tendsto (fun k => ‖P k - S k‖ ^ 2 / d k) atTop (𝓝 0) := by
  let e := fun k => Real.sqrt (A * g k)
  let D := Real.sqrt V + 2 / (1 - θ)
  let η := fun k => D * e k
  let r := fun k => p k / d k
  let w := fun k => ‖P k - r k • Y k‖ ^ 2 / p k
  have hδ : 0 < 1 - θ := sub_pos.mpr h.theta.2
  have hD : 0 < D := by unfold D; positivity
  have hr (k) : 0 < r k := div_pos (h.factor_pos k) (h.secant_pos k)
  have hw (k) : 0 ≤ w k := div_nonneg (sq_nonneg _) (h.factor_pos k).le
  have he (k) : 0 ≤ e k := Real.sqrt_nonneg _
  have hη (k) : 0 ≤ η k := mul_nonneg hD.le (he k)
  have ht : Tendsto (fun k => A * g k) atTop (𝓝 0) := by
    simpa using (h.global_convergence hg hd hc).const_mul A
  have het : Tendsto e atTop (𝓝 0) := by simpa [e] using ht.sqrt
  have hηt : Tendsto η atTop (𝓝 0) := by simpa [η] using het.const_mul D
  have hmono (k) : η (k+1) ≤ η k := mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hd k) hA)) hD.le
  obtain ⟨C,hC,hgood⟩ := hc (3 + 2 / (1 - θ)) (by positivity)
  have hzero : Tendsto (fun k => loss θ (r k) (w k)) atTop (𝓝 0) := by
    refine loss_zero (C := 2 * C) (by positivity) h.nonneg
      (fun k => loss_nonneg h.theta.2 (hr k) (hw k)) hη hmono hηt ?_
    filter_upwards [het.eventually (gt_mem_nhds zero_lt_one),
      hηt.eventually (gt_mem_nhds (show (0 : ℝ) < 1/8 by norm_num))] with k hek hηk
    have hsec : ‖Y k - S k‖ ^ 2 / d k ≤ e k ^ 2 := by
      unfold e
      rw [Real.sq_sqrt (mul_nonneg hA (hg k))]
      exact hu k
    have hn := near_solution h.theta (h.factor_pos k) (h.secant_pos k) h.bound_pos
      (hP k) (hY k) (h.bound k) (he k) hek.le hsec hηk.le
    refine ⟨(h.step k).trans hn.1, fun hk => ?_⟩
    have he' : e k ≤ 2 * C * (e k - e (k+1)) := by
      apply sqrt_drop (mul_nonneg hA (hg k)) (mul_nonneg hA (hg (k+1)))
        (mul_le_mul_of_nonneg_left (hd k) hA) hC
      linarith only [mul_le_mul_of_nonneg_left (hgood k (hn.2 hk)) hA]
    dsimp only [η]
    linarith only [mul_le_mul_of_nonneg_left he' hD.le]
  obtain ⟨hrt,hwt⟩ := ratios h.theta.2 hr hw hzero
  have hmajor : Tendsto (fun k => 4 *
      (r k * w k + (r k - 1) ^ 2 * V + A * g k)) atTop (𝓝 0) := by
    simpa using (((hrt.mul hwt).add (((hrt.sub_const 1).pow 2).mul_const V)).add ht).const_mul 4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmajor
    (fun k => div_nonneg (sq_nonneg _) (h.secant_pos k).le) (fun k => ?_)
  exact (residual_bound (P k) (Y k) (S k) (h.factor_pos k) (h.secant_pos k)).trans
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (h.bound k) (sq_nonneg _))) (hu k)) (by norm_num))

end QuasiNewton.Broyden
