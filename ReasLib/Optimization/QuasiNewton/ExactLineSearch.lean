/-
Released under Apache 2.0 license as described in the file LICENSE.
Mathematical reference: W. Sun and Y.-X. Yuan, Optimization Theory and Methods:
Nonlinear Programming, Theorem 5.4.7, equations (5.4.24)–(5.4.28).
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quasi-Newton steps under exact line search

An orthogonality identity for the new gradient and a directional secant error
bound force the step sizes to approach one. Only the derivative at the limit
needs a coercive quadratic form.
-/

public section

open Filter Topology

namespace QuasiNewton

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A strictly positive quadratic form on a finite-dimensional real inner product
space admits a uniform lower bound on all directions. -/
theorem exists_quadratic_lower_bound [FiniteDimensional ℝ E]
    {A : E →L[ℝ] E} (hA : ∀ x : E, x ≠ 0 → 0 < inner ℝ x (A x)) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : E, c * ‖x‖ ^ 2 ≤ inner ℝ x (A x) := by
  have hunit (x : E) (hx : x ≠ 0) : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := by
    simp [norm_smul, norm_ne_zero_iff.mpr hx]
  by_cases h : (Metric.sphere (0 : E) 1).Nonempty
  · obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn h
      (show Continuous (fun x : E ↦ inner ℝ x (A x)) from
        continuous_id.inner A.continuous).continuousOn
    refine ⟨inner ℝ u (A u), hA u ?_, ?_⟩
    · rintro rfl
      simp at hu
    intro x
    by_cases hx : x = 0
    · simp [hx]
    have hn := norm_pos_iff.mpr hx
    have hh : inner ℝ u (A u) ≤ inner ℝ (‖x‖⁻¹ • x) (A (‖x‖⁻¹ • x)) :=
      hmin (hunit x hx)
    rw [map_smul, real_inner_smul_left, real_inner_smul_right] at hh
    field_simp at hh
    exact hh
  · refine ⟨1, one_pos, fun x ↦ ?_⟩
    have hx : x = 0 := by
      by_contra hx
      exact h ⟨_, hunit x hx⟩
    simp [hx]

/-- A residual negligible relative to the step has negligible directional
pairing relative to a coercive quadratic form. -/
theorem inner_div_quadratic_tendsto_zero
    {A : E →L[ℝ] E} {s e : ℕ → E} {c : ℝ} (hc : 0 < c)
    (hA : ∀ u : E, c * ‖u‖ ^ 2 ≤ inner ℝ u (A u))
    (hs : ∀ᶠ k in atTop, s k ≠ 0)
    (he : Tendsto (fun k ↦ ‖e k‖ / ‖s k‖) atTop (𝓝 0)) :
    Tendsto (fun k ↦ inner ℝ (s k) (e k) / inner ℝ (s k) (A (s k))) atTop (𝓝 0) := by
  have hlim : Tendsto (fun k ↦ ‖e k‖ / ‖s k‖ / c) atTop (𝓝 0) := by
    simpa using he.div_const c
  have hb : ∀ᶠ k in atTop,
      |inner ℝ (s k) (e k) / inner ℝ (s k) (A (s k))| ≤ ‖e k‖ / ‖s k‖ / c := by
    filter_upwards [hs] with k hk
    have hp := norm_pos_iff.mpr hk
    have hq : 0 < c * ‖s k‖ ^ 2 := mul_pos hc (sq_pos_of_pos hp)
    rw [abs_div, abs_of_pos (hq.trans_le (hA (s k)))]
    calc
      _ ≤ ‖s k‖ * ‖e k‖ / (c * ‖s k‖ ^ 2) :=
        div_le_div₀ (by positivity) (abs_real_inner_le_norm _ _) hq (hA _)
      _ = _ := by field_simp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using hlim.neg) hlim
    (hb.mono fun _ hk ↦ (abs_le.mp hk).1) (hb.mono fun _ hk ↦ (abs_le.mp hk).2)

/-- Under the scaled quasi-Newton update, orthogonality of the new value to
the step and vanishing relative secant error imply convergence of the step
sizes to one. The hypotheses are only needed along the tail of the run. -/
theorem tendsto_one_of_orthogonal_secant
    {F : E → E} {x : ℕ → E} {z : E} {A : E →L[ℝ] E}
    {B : ℕ → E →L[ℝ] E} {α : ℕ → ℝ}
    (hF : HasStrictFDerivAt F A z) (hx : Tendsto x atTop (𝓝 z))
    {c : ℝ} (hc : 0 < c) (hA : ∀ u : E, c * ‖u‖ ^ 2 ≤ inner ℝ u (A u))
    (hs : ∀ᶠ k in atTop, x (k + 1) - x k ≠ 0)
    (hu : ∀ᶠ k in atTop, B k (x (k + 1) - x k) = -α k • F (x k))
    (ho : ∀ᶠ k in atTop, inner ℝ (x (k + 1) - x k) (F (x (k + 1))) = 0)
    (he : Tendsto (fun k ↦ ‖(B k - A) (x (k + 1) - x k)‖ / ‖x (k + 1) - x k‖)
      atTop (𝓝 0)) :
    Tendsto α atTop (𝓝 1) := by
  let s (k : ℕ) := x (k + 1) - x k
  let q (k : ℕ) := inner ℝ (s k) (A (s k))
  let pair (e : ℕ → E) (k : ℕ) := inner ℝ (s k) (e k) / q k
  let u (k : ℕ) := B k (s k)
  let v (k : ℕ) := F (x (k + 1)) - F (x k)
  have hq : ∀ᶠ k in atTop, 0 < q k := by
    filter_upwards [hs] with k hk
    exact (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hk))).trans_le (hA _)
  have hpair (e : ℕ → E)
      (err : Tendsto (fun k ↦ ‖e k - A (s k)‖ / ‖s k‖) atTop (𝓝 0)) :
      Tendsto (pair e) atTop (𝓝 1) := by
    have h := inner_div_quadratic_tendsto_zero (s := s) (e := fun k ↦ e k - A (s k))
      hc hA hs err
    apply (show Tendsto _ _ (𝓝 (1 : ℝ)) from (zero_add (1 : ℝ)) ▸ (h.add_const 1)).congr'
    filter_upwards [hq] with k hk
    dsimp only [pair, q] at *
    rw [inner_sub_right, sub_div, div_self hk.ne', sub_add_cancel]
  have h₁ := hpair u he
  have h₂ : Tendsto (pair v) atTop (𝓝 1) := by
    apply hpair
    have hxx : Tendsto (fun k ↦ (x (k + 1), x k)) atTop (𝓝 (z, z)) :=
      ((tendsto_add_atTop_iff_nat 1).2 hx).prodMk_nhds hx
    exact (hF.isLittleO.comp_tendsto hxx).norm_norm.tendsto_div_nhds_zero
  have hquot : Tendsto (fun k ↦ pair u k / pair v k) atTop (𝓝 1) := by
    simpa using! h₁.div h₂ one_ne_zero
  apply hquot.congr'
  filter_upwards [hu, ho, h₂.eventually_ne one_ne_zero] with k hku hko hkv
  apply (div_eq_iff hkv).mpr
  change inner ℝ (s k) (B k (s k)) / q k =
    α k * (inner ℝ (s k) (F (x (k + 1)) - F (x k)) / q k)
  change B k (s k) = -α k • F (x k) at hku
  change inner ℝ (s k) (F (x (k + 1))) = 0 at hko
  rw [hku, real_inner_smul_right, inner_sub_right, hko]
  ring

end QuasiNewton
