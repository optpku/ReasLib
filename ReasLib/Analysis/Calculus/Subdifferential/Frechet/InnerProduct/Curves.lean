/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.Subdifferential.Frechet.InnerProduct.WithTop
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Fréchet subgradients along differentiable curves

For a function that can take the value positive infinity, Fréchet
subgradient membership at a finite base value can be tested by a real
support inequality on nearby points with finite values.

If an extended-real objective agrees along a differentiable curve near
a parameter with a differentiable real function, every Fréchet subgradient
at the corresponding point pairs with the curve velocity to give the real
function's derivative at that parameter.
-/

public section

open scoped BigOperators Topology

open scoped RealInnerProductSpace in
/-- At a finite base value, Fréchet membership is local real
lower support tested only at points with finite values. -/
lemma Subdifferential.mem_frechet_finite_support_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {F : E → WithTop ℝ} {x v : E} {a : ℝ}
    (hx : F x = (a : WithTop ℝ)) :
    v ∈ frechet (WithBot.some ∘ F) x ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ y (b : ℝ),
        F y = (b : WithTop ℝ) → dist y x < δ → a + (⟪v, y - x⟫ - ε * ‖y - x‖) ≤ b := by
  have hx' : (WithBot.some ∘ F : E → EReal) x = (a : EReal) := congrArg WithBot.some hx
  -- Restrict the eventual support inequality to finite values inside a metric ball.
  constructor
  · intro hv ε hε
    obtain ⟨δ, hδ, hSupport⟩ := Metric.eventually_nhds_iff.mp ((mem_frechet_iff.mp hv).2.2 ε hε)
    refine ⟨δ, hδ, fun y b hy hyδ ↦ ?_⟩
    have hy' : (WithBot.some ∘ F : E → EReal) y = (b : EReal) := congrArg WithBot.some hy
    simpa only [hx', hy', ← EReal.coe_add, EReal.coe_le_coe_iff] using hSupport hyδ
  · intro hSupport
    refine mem_frechet_iff.mpr ⟨WithBot.coe_ne_bot, hx' ▸ EReal.coe_lt_top a, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hBall⟩ := hSupport ε hε
    refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun {y} hyδ ↦ ?_⟩
    -- Comparisons at top hold automatically; all other comparisons are real.
    by_cases hy : F y = ⊤
    · have hy' : (WithBot.some ∘ F : E → EReal) y = ⊤ := congrArg WithBot.some hy
      rw [hy']
      exact le_top
    · obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp hy
      have hy' : (WithBot.some ∘ F : E → EReal) y = (b : EReal) := congrArg WithBot.some hb.symm
      simpa only [hx', hy', ← EReal.coe_add, EReal.coe_le_coe_iff] using hBall y b hb.symm hyδ

open scoped RealInnerProductSpace in
/-- Along a differentiable curve with a differentiable finite
objective value, each Fréchet subgradient pairs with the velocity to give the value derivative. -/
lemma Subdifferential.inner_deriv_eq_of_mem_frechet {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {σ : E → EReal} {γ : ℝ → E} {g : ℝ → ℝ} {t b : ℝ} {u v : E}
    (hγ : HasDerivAt γ u t) (hg : HasDerivAt g b t)
    (hVal : ∀ᶠ r in 𝓝 t, σ (γ r) = (g r : EReal)) (hv : v ∈ frechet σ (γ t)) :
    ⟪v, u⟫ = b := by
  -- Pull real support back to the curve, before dividing by a signed increment.
  have hSupport (ε : ℝ) (hε : 0 < ε) : ∀ᶠ r in 𝓝 t,
      g t + (⟪v, γ r - γ t⟫ - ε * ‖γ r - γ t‖) ≤ g r := by
    have hBase := Filter.Eventually.self_of_nhds hVal
    filter_upwards [hVal, hγ.continuousAt.eventually ((mem_frechet_iff.mp hv).2.2 ε hε)]
      with r hr hs
    simpa only [hBase, hr, ← EReal.coe_add, EReal.coe_le_coe_iff] using hs
  have hSlope (r : ℝ) : (r - t) • slope γ t r = γ r - γ t := sub_smul_slope γ t r
  have hInner {L : Filter ℝ} (hL : L ≤ 𝓝[≠] t) :
      Filter.Tendsto (fun r ↦ ⟪v, slope γ t r⟫) L (𝓝 ⟪v, u⟫) :=
    Filter.Tendsto.inner tendsto_const_nhds (hγ.tendsto_slope.mono_left hL)
  -- The positive and negative increments give the two directions of the identity.
  have hRight (ε : ℝ) (hε : 0 < ε) : ⟪v, u⟫ - ε * ‖u‖ ≤ b := by
    refine le_of_tendsto_of_tendsto
      ((hInner (nhdsGT_le_nhdsNE t)).sub
        ((hγ.tendsto_slope.mono_left (nhdsGT_le_nhdsNE t)).norm.const_mul ε))
      (hg.tendsto_slope.mono_left (nhdsGT_le_nhdsNE t)) ?_
    have hNear := (hSupport ε hε).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi t))
    filter_upwards [hNear, self_mem_nhdsWithin (a := t) (s := Set.Ioi t)] with r hr htr
    have hd : 0 < r - t := sub_pos.mpr htr
    rw [← hSlope, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hd] at hr
    rw [slope_def_field, le_div_iff₀ hd]
    linear_combination hr
  have hLeft (ε : ℝ) (hε : 0 < ε) : b ≤ ⟪v, u⟫ + ε * ‖u‖ := by
    refine le_of_tendsto_of_tendsto (hg.tendsto_slope.mono_left (nhdsLT_le_nhdsNE t))
      ((hInner (nhdsLT_le_nhdsNE t)).add
        ((hγ.tendsto_slope.mono_left (nhdsLT_le_nhdsNE t)).norm.const_mul ε)) ?_
    have hNear := (hSupport ε hε).filter_mono (nhdsWithin_le_nhds (s := Set.Iio t))
    filter_upwards [hNear, self_mem_nhdsWithin (a := t) (s := Set.Iio t)] with r hr hrt
    have hd : r - t < 0 := sub_neg.mpr hrt
    rw [← hSlope, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_neg hd] at hr
    rw [slope_def_field, div_le_iff_of_neg hd]
    linear_combination hr
  -- Send the positive support-error parameter to zero in both bounds.
  have hClose {x y : ℝ} (h : ∀ ε : ℝ, 0 < ε → x ≤ y + ε * ‖u‖) : x ≤ y := by
    have hId : Filter.Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      Filter.tendsto_id.mono_left nhdsWithin_le_nhds
    have hLim : Filter.Tendsto (fun ε : ℝ ↦ y + ε * ‖u‖) (𝓝[>] 0) (𝓝 y) := by
      simpa only [id_eq, zero_mul, add_zero] using (hId.mul_const ‖u‖).const_add y
    exact ge_of_tendsto hLim (Filter.Eventually.mono self_mem_nhdsWithin h)
  exact le_antisymm (hClose (fun ε hε ↦ sub_le_iff_le_add.mp (hRight ε hε))) (hClose hLeft)
