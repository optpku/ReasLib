/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import ReasLib.Analysis.PSeries
public import ReasLib.Optimization.DFP.TwoPhaseControls.SlowCurve.ScaleAsymptotics

/-!
# Summability of powers of the DFP slow scale

For sufficiently small positive orbits on the invariant slow graph, the scale
`ε n` is asymptotic to `((9 / 2) * n) ^ (-1 / 3)` with a real exponent.
Comparison with the corresponding power series proves that the fourth powers
are summable and the series of squares diverges.
-/

public section

open Filter
open scoped Asymptotics Topology

namespace DFP.TwoLeg

/-- Along every sufficiently small positive orbit on an invariant slow graph with the
prescribed fifth-order jets, the fourth powers of the scale form a summable series. -/
theorem slowCurveScaleFourthPowerSummable (p h : ℝ → ℝ)
    (h_invariant :
      (fun ε ↦ stateMap (ε, p ε, h ε)) =ᶠ[𝓝 0]
        (fun ε ↦
          let ε' := (stateMap (ε, p ε, h ε)).1
          (ε', p ε', h ε')))
    (h_pJet :
      (fun ε : ℝ ↦ p ε - (2 + (198 / 5) * ε ^ 3 - (9 / 5) * ε ^ 4)) =O[𝓝 0]
        (fun ε : ℝ ↦ ε ^ 5))
    (h_hJet : (fun ε : ℝ ↦ h ε - (1 + 8 * ε ^ 3)) =O[𝓝 0]
      (fun ε : ℝ ↦ ε ^ 5)) :
    ∃ εbar > 0, ∀ ε₀ ∈ Set.Ioc 0 εbar,
      let ε n := (stateMap^[n] (ε₀, p ε₀, h ε₀)).1
      Summable (fun j : ℕ ↦ ε j ^ 4) := by
  obtain ⟨εbar, hεbar, hscale⟩ :=
    slowCurveScaleAsymptotic p h h_invariant h_pJet h_hJet
  refine ⟨εbar, hεbar, ?_⟩
  intro ε₀ hε₀
  dsimp only
  let εseq : ℕ → ℝ := fun j ↦ (stateMap^[j] (ε₀, p ε₀, h ε₀)).1
  let C : ℝ := (9 / 2 : ℝ) ^ (-(1 : ℝ) / 3)
  have hconstNonneg : 0 ≤ (9 / 2 : ℝ) := by
    norm_num
  have hright : (fun j : ℕ ↦
      ((9 / 2 : ℝ) * (j : ℝ)) ^ (-(1 : ℝ) / 3)) =
      (fun j : ℕ ↦ C * (j : ℝ) ^ (-(1 : ℝ) / 3)) := by
    funext j
    dsimp only [C]
    rw [Real.mul_rpow hconstNonneg (Nat.cast_nonneg j)]
  have hscalePoint := hscale ε₀ hε₀
  have hscale' : εseq ~[atTop]
      (fun j : ℕ ↦ C * (j : ℝ) ^ (-(1 : ℝ) / 3)) := by
    apply hscalePoint.congr_right
    exact Filter.Eventually.of_forall (fun j ↦ congrFun hright j)
  have hpow : (fun j : ℕ ↦ (C * (j : ℝ) ^ (-(1 : ℝ) / 3)) ^ 4) =
      (fun j : ℕ ↦ C ^ 4 * (j : ℝ) ^ (-(4 : ℝ) / 3)) := by
    funext j
    rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg j)]
    congr 2
    norm_num
  have hmodel : Summable (fun j : ℕ ↦
      (C * (j : ℝ) ^ (-(1 : ℝ) / 3)) ^ 4) := by
    rw [hpow]
    exact (Real.summable_nat_rpow.mpr (by norm_num : -(4 : ℝ) / 3 < -1)).mul_left _
  have hresult : Summable (fun j : ℕ ↦ εseq j ^ 4) :=
    (hscale'.pow 4).summable_iff_nat.mpr hmodel
  simpa only [εseq] using hresult

/-- Along every sufficiently small positive orbit on an invariant slow graph with the
prescribed fifth-order jets, the square powers of the scale do not form a summable series. -/
theorem slowCurveScaleSquareNotSummable (p h : ℝ → ℝ)
    (h_invariant :
      (fun ε ↦ stateMap (ε, p ε, h ε)) =ᶠ[𝓝 0]
        (fun ε ↦
          let ε' := (stateMap (ε, p ε, h ε)).1
          (ε', p ε', h ε')))
    (h_pJet :
      (fun ε : ℝ ↦ p ε - (2 + (198 / 5) * ε ^ 3 - (9 / 5) * ε ^ 4)) =O[𝓝 0]
        (fun ε : ℝ ↦ ε ^ 5))
    (h_hJet : (fun ε : ℝ ↦ h ε - (1 + 8 * ε ^ 3)) =O[𝓝 0]
      (fun ε : ℝ ↦ ε ^ 5)) :
    ∃ εbar > 0, ∀ ε₀ ∈ Set.Ioc 0 εbar,
      let ε n := (stateMap^[n] (ε₀, p ε₀, h ε₀)).1
      ¬ Summable (fun j : ℕ ↦ ε j ^ 2) := by
  obtain ⟨εbar, hεbar, hscale⟩ :=
    slowCurveScaleAsymptotic p h h_invariant h_pJet h_hJet
  refine ⟨εbar, hεbar, ?_⟩
  intro ε₀ hε₀
  dsimp only
  let εseq : ℕ → ℝ := fun j ↦ (stateMap^[j] (ε₀, p ε₀, h ε₀)).1
  let C : ℝ := (9 / 2 : ℝ) ^ (-(1 : ℝ) / 3)
  have hC : 0 < C := by
    dsimp only [C]
    positivity
  have hconstNonneg : 0 ≤ (9 / 2 : ℝ) := by
    norm_num
  have hright : (fun j : ℕ ↦
      ((9 / 2 : ℝ) * (j : ℝ)) ^ (-(1 : ℝ) / 3)) =
      (fun j : ℕ ↦ C * (j : ℝ) ^ (-(1 : ℝ) / 3)) := by
    funext j
    dsimp only [C]
    rw [Real.mul_rpow hconstNonneg (Nat.cast_nonneg j)]
  have hscalePoint := hscale ε₀ hε₀
  have hscale' : εseq ~[atTop]
      (fun j : ℕ ↦ C * (j : ℝ) ^ (-(1 : ℝ) / 3)) := by
    apply hscalePoint.congr_right
    exact Filter.Eventually.of_forall (fun j ↦ congrFun hright j)
  have hpow : (fun j : ℕ ↦ (C * (j : ℝ) ^ (-(1 : ℝ) / 3)) ^ 2) =
      (fun j : ℕ ↦ C ^ 2 * (j : ℝ) ^ (-(2 : ℝ) / 3)) := by
    funext j
    rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg j)]
    congr 2
    norm_num
  have hresult : ¬ Summable (fun j : ℕ ↦ εseq j ^ 2) := by
    intro hsum
    have hmodel : Summable (fun j : ℕ ↦
        (C * (j : ℝ) ^ (-(1 : ℝ) / 3)) ^ 2) :=
      (hscale'.pow 2).summable_iff_nat.mp hsum
    rw [hpow, summable_mul_left_iff (pow_ne_zero 2 hC.ne')] at hmodel
    have hexponent := Real.summable_nat_rpow.mp hmodel
    norm_num at hexponent
  simpa only [εseq] using hresult

end DFP.TwoLeg
