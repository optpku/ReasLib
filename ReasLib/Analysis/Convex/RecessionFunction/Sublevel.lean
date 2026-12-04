/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Shu Miao, Zaiwen Wen
-/

module

public import ReasLib.Analysis.Convex.EReal
public import ReasLib.Analysis.Convex.ProperFunction
public import ReasLib.Analysis.Convex.RecessionFunction
public import ReasLib.Analysis.Convex.RecessionCone.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-!
# Recession cones of sublevel sets

For a closed proper convex function, every nonempty real sublevel set
has the same recession directions. These are the directions of
nonpositive recession value, or equivalently the directions along
which the function is nonincreasing from every base point. The
lineality of these sublevel sets is the constancy space of the
recession profile. In finite dimension, one nonempty bounded sublevel
set implies boundedness of every real sublevel set.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 8.
-/

public section

open Filter
open scoped Topology

namespace ERealFunction

/-- A recession direction of a Jensen-convex extended-real-valued function is a recession
direction of every real sublevel set. -/
theorem recessionConeEReal_subset_rayRecessionCone_sublevel
    {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → EReal}
    (hfconv : IsConvex f) {α : ℝ} :
    recessionConeEReal f ⊆ Set.rayRecessionCone ℝ (realSublevelSet f α) := by
  intro y hy
  apply mem_recessionCone_of_add_mem (hfconv.convex_realSublevelSet α)
  intro x hx
  have hxdom : x ∈ effective_domain f := lt_of_le_of_lt hx (EReal.coe_lt_top α)
  exact (recessionConeEReal_step f hy hxdom).1.trans hx

/-- Every recession direction of a nonempty real sublevel set of a proper Jensen-convex lower
semicontinuous function is a recession direction of the function. -/
theorem rayRecessionCone_sublevel_subset_recessionConeEReal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → EReal}
    (hf : IsProperExtendedRealFunction f) (hfconv : IsConvex f)
    (hf_closed : LowerSemicontinuous f) {α : ℝ} (hne : (realSublevelSet f α).Nonempty) :
    Set.rayRecessionCone ℝ (realSublevelSet f α) ⊆ recessionConeEReal f := by
  intro y hy
  obtain ⟨x₀, hx₀⟩ := hne
  refine (mem_recessionConeEReal_iff f y).mpr fun x hx => EReal.sub_nonpos.mpr ?_
  let β := (f x).toReal
  have hβ : (β : EReal) = f x := EReal.coe_toReal (ne_of_lt hx) (hf.ne_bot x)
  let b (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let u (n : ℕ) : E := (1 - b n) • x + b n • (x₀ + ((n : ℝ) + 1) • y)
  let r (n : ℕ) : ℝ := (1 - b n) * β + b n * α
  have hb : Tendsto b atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  -- The distant point on the sublevel ray contributes a unit translation in the limit.
  have hu_eq (n : ℕ) : u n = x + y + b n • (x₀ - x) := by
    have hb_mul : b n * ((n : ℝ) + 1) = 1 := by
      have hn : 0 < (n : ℝ) + 1 := by positivity
      exact div_mul_cancel₀ 1 hn.ne'
    simp only [u, smul_add, smul_smul, hb_mul, one_smul, sub_smul, smul_sub]
    abel
  have hu : Tendsto u atTop (𝓝 (x + y)) := by
    simpa only [show u = fun n => x + y + b n • (x₀ - x) from funext hu_eq, zero_smul, add_zero]
      using (tendsto_const_nhds (x := x + y)).add (hb.smul_const (x₀ - x))
  have hr : Tendsto r atTop (𝓝 β) := by
    simpa only [sub_zero, one_mul, zero_mul, add_zero] using
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hb).mul_const β).add (hb.mul_const α)
  -- The real comparison heights give epigraph points, and the limit stays in the epigraph.
  have hseq (n : ℕ) : (u n, r n) ∈ realEpigraph f := by
    have hn : 1 ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
    have hb₀ : 0 ≤ b n := div_nonneg zero_le_one (zero_le_one.trans hn)
    have hb₁ : b n ≤ 1 := (div_le_one (zero_lt_one.trans_le hn)).mpr hn
    have hz : f (x₀ + ((n : ℝ) + 1) • y) ≤ (α : EReal) :=
      Set.mem_rayRecessionCone_iff.mp hy hx₀ _ (zero_le_one.trans hn)
    have hweights := (isConvex_iff_two_weights f).mp hfconv
    have hj := hweights (x := x)
      (y := x₀ + ((n : ℝ) + 1) • y) (a := 1 - b n) (b := b n)
      (sub_nonneg.mpr hb₁) hb₀ (sub_add_cancel _ _)
    have hmul := mul_le_mul_of_nonneg_left hz (EReal.coe_nonneg.mpr hb₀)
    change f (u n) ≤ (r n : EReal)
    calc
      f (u n) ≤ ((1 - b n : ℝ) : EReal) * f x +
          (b n : EReal) * f (x₀ + ((n : ℝ) + 1) • y) := hj
      _ ≤ ((1 - b n : ℝ) : EReal) * f x + (b n : EReal) * (α : EReal) :=
        add_le_add le_rfl hmul
      _ = (r n : EReal) := by
        rw [← hβ]
        simp only [r, EReal.coe_add, EReal.coe_mul]
  have hlim := hf_closed.isClosed_real_epigraph.mem_of_tendsto
    (hu.prodMk_nhds hr) (Eventually.of_forall hseq)
  change f (x + y) ≤ (β : EReal) at hlim
  exact hβ ▸ hlim

end ERealFunction
