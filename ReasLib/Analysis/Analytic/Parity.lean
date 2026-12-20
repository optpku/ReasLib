/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, ReasLib, ReasBook
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module
import Mathlib.Analysis.Analytic.Constructions

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Parity and removal of a simple pole

The divided difference of an odd function at zero is even. Taking its
reciprocal preserves parity, so the next divided difference vanishes
at the centre and gives the regular part of the reciprocal.
-/

public section

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Differentiating an even function gives an odd function, including at points
where Lean assigns zero to the derivative. -/
theorem Function.Even.deriv_odd {f : 𝕜 → E} (h : Function.Even f) :
    Function.Odd (deriv f) := by
  intro x
  have he := deriv_comp_neg f x
  rw [funext h] at he
  exact neg_eq_iff_eq_neg.mp he.symm

/-- Evenness forces the derivative to vanish at the centre, including for
maps into an arbitrary normed space. -/
theorem Function.Even.deriv_zero [CharZero 𝕜] {f : 𝕜 → E} (h : Function.Even f) :
    deriv f 0 = 0 := by
  have he := h.deriv_odd 0
  rw [neg_zero] at he
  have hd : (2 : 𝕜) • deriv f 0 = 0 := by
    rw [two_smul]
    exact neg_eq_iff_add_eq_zero.mp he.symm
  exact (smul_eq_zero.mp hd).resolve_left two_ne_zero

theorem AnalyticAt.dslope_same {x : 𝕜} {f : 𝕜 → 𝕜} (hf : AnalyticAt 𝕜 f x) :
    AnalyticAt 𝕜 (dslope f x) x := by
  obtain ⟨_, hp⟩ := hf
  exact ⟨_, hp.has_fpower_series_dslope_fslope⟩

/-- The divided difference is analytic at every point where the function is
analytic. The centre may lie outside the domain of analyticity. -/
theorem AnalyticAt.dslope {x : 𝕜} {f : 𝕜 → 𝕜} (hf : AnalyticAt 𝕜 f x) (a : 𝕜) :
    AnalyticAt 𝕜 (dslope f a) x := by
  rcases eq_or_ne x a with rfl | h
  · exact hf.dslope_same
  refine ((hf.sub (analyticAt_const (v := f a))).div
    (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr h)).congr ?_
  filter_upwards [eventually_ne_nhds h] with y hy
  rw [dslope_of_ne _ hy, slope_def_field]
  rfl

/-- For an odd analytic function with a simple zero, the principal part of
its reciprocal accounts for the whole singularity and the constant term. -/
theorem Function.Odd.analyticAt_inv_sub [CharZero 𝕜] {f : 𝕜 → 𝕜} (ho : Function.Odd f)
    (hf : AnalyticAt 𝕜 f 0) (hd : deriv f 0 ≠ 0) :
    AnalyticAt 𝕜 (fun z ↦ (f z)⁻¹ - (z * deriv f 0)⁻¹) 0 := by
  let g (z : 𝕜) := (dslope f 0 z)⁻¹
  have hg : AnalyticAt 𝕜 g 0 := hf.dslope_same.inv (by rwa [dslope_same])
  have he : Function.Even g := by
    intro z
    by_cases hz : z = 0
    · simp [hz]
    simp [g, dslope_of_ne _ hz, dslope_of_ne _ (neg_ne_zero.mpr hz), slope_def_field, ho z,
      ho.map_zero]
  suffices (fun z ↦ (f z)⁻¹ - (z * deriv f 0)⁻¹) = dslope g 0 by
    rw [this]
    exact hg.dslope_same
  funext z
  by_cases hz : z = 0
  · simp [hz, ho.map_zero, he.deriv_zero]
  rw [dslope_of_ne _ hz, slope_def_field]
  simp only [g, dslope_of_ne _ hz, slope_def_field, ho.map_zero, sub_zero, dslope_same,
    inv_div, sub_div, mul_inv]
  rw [div_right_comm, div_self hz, one_div]
  ring
