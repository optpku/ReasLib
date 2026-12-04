/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
-/

module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import ReasLib.Analysis.Convex.RecessionFunction.Epigraph
public import ReasLib.Analysis.Convex.GammaZero
public import ReasLib.Analysis.Convex.DirectionalDifferenceQuotient
import ReasLib.Topology.Semicontinuity.EReal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Calculus of recession functions

For a proper lower semicontinuous convex function, the recession value is
the supremum and the limit of directional difference quotients along a ray
starting at any point of the effective domain. The scaled function values
along the ray have the same limit. The recession function belongs to
`Γ₀(H)` under the module's inner-product-space hypotheses.

Recession commutes with addition when the effective domains intersect and with
continuous linear precomposition when the range meets the effective domain.
A positively homogeneous member of `Γ₀(H)` vanishing at zero equals its
recession function.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator
  Theory in Hilbert Spaces* (2017), Chapter 9.
-/

public section

open Filter
open scoped Pointwise Topology

universe u v

namespace ERealFunction

section Linear

variable {H : Type u} [TopologicalSpace H] [AddCommGroup H] [Module ℝ H] [SequentialSpace H]
  [IsTopologicalAddGroup H] [ContinuousSMul ℝ H]

/-- Translating the argument of a lower semicontinuous function and subtracting
its finite value at the translation point preserves lower semicontinuity. -/
private theorem translated_increment_lowerSemicontinuous
    (f : H → Set.Ioi (⊥ : EReal))
    (hf_lsc : LowerSemicontinuous (fun z : H ↦ (f z : EReal)))
    {x : H} (hx : x ∈ effectiveDomain f) :
    LowerSemicontinuous (fun y : H ↦ (f (x + y) : EReal) - (f x : EReal)) := by
  -- Compose lower semicontinuity with translation by `x`.
  have htranslate : Continuous (fun y : H ↦ x + y) := continuous_const.add continuous_id
  have hcomp : LowerSemicontinuous (fun y : H ↦ (f (x + y) : EReal)) :=
    hf_lsc.comp htranslate
  have hx_top : (f x : EReal) ≠ ⊤ := ne_of_lt ((mem_effectiveDomain_iff).mp hx)
  have hx_bot : (f x : EReal) ≠ ⊥ := by
    exact ne_of_gt (show (⊥ : EReal) < (f x : EReal) from (f x).2)
  have hconst :
      LowerSemicontinuous (fun _ : H ↦ ((-((f x : EReal).toReal) : ℝ) : EReal)) :=
    lowerSemicontinuous_const
  -- Rewrite subtraction by the finite value `f x` as addition of a constant real cast.
  have hadd := LowerSemicontinuous.ereal_add hcomp hconst
  simpa [sub_eq_add_neg, EReal.coe_toReal hx_top hx_bot] using hadd

omit [TopologicalSpace H] [SequentialSpace H] [IsTopologicalAddGroup H] [ContinuousSMul ℝ H] in
/-- The translation recession cone of a convex set is convex. -/
private theorem translationRecessionCone_convex {C : Set H}
    (hC_convex : Convex ℝ C) :
    Convex ℝ (Set.translationRecessionCone C) := by
  -- Unfold the recession-cone condition and use convexity on translated points of `C`.
  rw [convex_iff_add_mem]
  intro x hx y hy a b ha hb hab
  rw [Set.mem_translationRecessionCone_iff] at hx hy ⊢
  intro z hz
  rcases Set.mem_add.1 hz with ⟨w, hw, c, hc, rfl⟩
  have hw' : w = a • x + b • y := by
    simpa using hw
  subst hw'
  have hxz : x + c ∈ C := by
    exact hx (Set.add_mem_add (by simp) hc)
  have hyz : y + c ∈ C := by
    exact hy (Set.add_mem_add (by simp) hc)
  have hcombo : a • (x + c) + b • (y + c) ∈ C := by
    exact (convex_iff_add_mem.1 hC_convex) hxz hyz ha hb hab
  have hrewrite : a • (x + c) + b • (y + c) = a • x + b • y + c := by
    calc
      a • (x + c) + b • (y + c) = (a • x + a • c) + (b • y + b • c) := by
        rw [smul_add, smul_add]
      _ = (a • x + b • y) + (a • c + b • c) := by
        abel
      _ = (a • x + b • y) + (a + b) • c := by
        rw [← add_smul]
      _ = (a • x + b • y) + c := by
        rw [hab, one_smul]
      _ = a • x + b • y + c := by
        rw [add_assoc]
  exact hrewrite ▸ hcombo

/-- The recession function of a member of `Γ₀(H)` also belongs to `Γ₀(H)`. -/
-- Proof sketch: combine the epigraph description of the recession function with stability of lower
-- semicontinuity and convexity under the pointwise-supremum formula from the definition.
theorem recessionFunction_mem_gammaZero
    (f : H → Set.Ioi (⊥ : EReal)) (hf : f ∈ Γ₀(H)) :
    recession f hf.2.nonempty ∈ Γ₀(H) := by
  rw [mem_gammaZero_iff]
  refine ⟨?_, ?_⟩
  · -- Lower semicontinuity comes from the `iSup` formula and the translated-increment helper.
    let g : H → EReal :=
      fun y ↦ ⨆ x : effectiveDomain f, ((f ((x : H) + y) : EReal) - (f x : EReal))
    have hg_lsc : LowerSemicontinuous g := by
      -- Each translated increment is lower semicontinuous, so the indexed supremum is too.
      simpa [g] using
        lowerSemicontinuous_iSup
          (fun x : effectiveDomain f ↦ translated_increment_lowerSemicontinuous f hf.1 x.2)
    -- The helper `iSup` formula identifies `g` with the recession function.
    have hg_eq : g = fun y : H ↦ (recession f hf.2.nonempty y : EReal) := by
      funext y
      simpa [g] using
        (recession_eq_iSup_increment f hf.2.nonempty y).symm
    simpa [hg_eq] using hg_lsc
  · -- Convexity is inherited from the epigraph identification with the recession cone.
    have hconv_epi_rec :
        Convex ℝ (realEpigraph (fun y : H ↦ (recession f hf.2.nonempty y : EReal))) := by
      rw [realEpigraph_recession_eq_translationRecessionCone]
      exact translationRecessionCone_convex (convex_epigraph_asEReal_of_mem_gammaZero hf)
    have hzero_mem :
        (0 : H) ∈ effectiveDomain (recession f hf.2.nonempty) := by
      -- At `0`, every translated increment is zero, so the recession value is exactly `0`.
      rw [mem_effectiveDomain_iff]
      rcases hf.2.nonempty with ⟨x, hx⟩
      have hzero_image :
          ((fun a : H ↦ (f (a + 0) : EReal) - (f a : EReal)) '' effectiveDomain f) =
            ({0} : Set EReal) := by
        ext t
        constructor
        · rintro ⟨a, ha, rfl⟩
          have ha_top : (f a : EReal) ≠ ⊤ := ne_of_lt ((mem_effectiveDomain_iff).mp ha)
          have ha_bot : (f a : EReal) ≠ ⊥ := by
            exact ne_of_gt (show (⊥ : EReal) < (f a : EReal) from (f a).2)
          change ((f (a + 0) : EReal) - (f a : EReal)) = 0
          rw [add_zero]
          exact EReal.sub_self ha_top ha_bot
        · intro ht
          rw [Set.mem_singleton_iff] at ht
          subst ht
          refine ⟨x, hx, ?_⟩
          have hx_top : (f x : EReal) ≠ ⊤ := ne_of_lt ((mem_effectiveDomain_iff).mp hx)
          have hx_bot : (f x : EReal) ≠ ⊥ := by
            exact ne_of_gt (show (⊥ : EReal) < (f x : EReal) from (f x).2)
          change ((f (x + 0) : EReal) - (f x : EReal)) = 0
          rw [add_zero]
          exact EReal.sub_self hx_top hx_bot
      rw [recession_apply]
      change sSup ((fun a : H ↦ (f (a + 0) : EReal) - (f a : EReal)) '' effectiveDomain f) < ⊤
      rw [hzero_image, csSup_singleton]
      exact EReal.coe_lt_top 0
    refine ⟨⟨0, hzero_mem⟩, subset_rfl, ?_⟩
    intro x hx y hy α hα hα_lt_one
    have hcoef : (1 - (α : EReal)) = ((1 - α : ℝ) : EReal) := by
      rw [EReal.coe_sub]
      norm_num
    rw [hcoef]
    exact (convex_realEpigraph_iff_jensen_on_effective_domain _).1 hconv_epi_rec hx hy hα hα_lt_one

/-- A finite real value divided by a positive step tends to zero in `EReal` as
the step tends to infinity. -/
-- Proof sketch: first prove the corresponding real limit, then transport it through the real
-- coercion into `EReal`.
private theorem ereal_coe_div_tendsto_zero_atTop
    (c : ℝ) :
    Filter.Tendsto (fun α : Set.Ioi (0 : ℝ) ↦ ((c : EReal) / (α : ℝ)))
      Filter.atTop (nhds (0 : EReal)) := by
  -- The subtype coercion from `ℝ_{++}` to `ℝ` preserves the `atTop` filter.
  have hcoe : Filter.Tendsto (fun α : Set.Ioi (0 : ℝ) ↦ (α : ℝ)) Filter.atTop Filter.atTop := by
    simpa [Filter.Tendsto] using (map_val_Ioi_atTop (0 : ℝ))
  have hreal :
      Filter.Tendsto (fun α : Set.Ioi (0 : ℝ) ↦ c / (α : ℝ)) Filter.atTop (nhds (0 : ℝ)) := by
    -- The real-valued reciprocal tends to `0`, so multiplying by the constant `c` still tends to `0`.
    simpa [div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hcoe))
  have hEq :
      (fun α : Set.Ioi (0 : ℝ) ↦ ((c : EReal) / (α : ℝ))) =
        fun α : Set.Ioi (0 : ℝ) ↦ ((c / (α : ℝ) : ℝ) : EReal) := by
    funext α
    rw [← EReal.coe_div]
  -- The `EReal` statement is exactly the coercion of the real-valued limit.
  rw [hEq]
  simpa using (EReal.tendsto_coe.2 hreal)

/-- The perturbed point based at `z` equals an affine combination of `z`
and the ray point `x + β • y`. -/
-- Proof sketch: expand both sides with `smul_add`, use bilinearity, and simplify the scalar
-- coefficients with the identity `(1 / β) * β = 1`.
private theorem translated_increment_argument_eq
    (x z y : H) {β : ℝ} (hβ : β ≠ 0) :
    z + (y + β⁻¹ • (x - z)) =
      (1 - 1 / β) • z + (1 / β) • (x + β • y) := by
  -- Rewrite the right-hand side into the additive form appearing on the left.
  calc
    z + (y + β⁻¹ • (x - z))
        = z + y + β⁻¹ • x - β⁻¹ • z := by
            simp [sub_eq_add_neg, smul_add, add_assoc, add_left_comm, add_comm]
    _ = (1 - 1 / β) • z + (1 / β) • x + y := by
          simp [sub_eq_add_neg, one_div, smul_add, add_smul, add_assoc, add_left_comm, add_comm]
    _ = (1 - 1 / β) • z + (1 / β) • (x + β • y) := by
          rw [smul_add]
          simp [smul_smul, one_div, inv_mul_cancel₀ hβ, add_assoc]

/-- The increasing positive-step directional quotients converge to the supremum
of their range. -/
-- Proof sketch: apply monotone convergence on `EReal` and rewrite the resulting `iSup` as the
-- `sSup` of the range.
private theorem tendsto_directionalDifferenceQuotient_to_sSup
    (f : H → Set.Ioi (⊥ : EReal)) (hf : f ∈ Γ₀(H))
    {x : H} (hx : x ∈ effectiveDomain f) (y : H) :
    Filter.Tendsto (directionalDifferenceQuotient f x y) Filter.atTop
      (nhds (sSup (Set.range (directionalDifferenceQuotient f x y)))) := by
  -- Monotone convergence identifies the limit with the supremum of the range.
  have hmono := directionalDifferenceQuotient_monotone f hf.2 hx y
  simpa [sSup_range] using tendsto_atTop_iSup hmono

/-- The scaled ray value is the directional difference quotient plus the base
value divided by the same positive step. -/
-- Proof sketch: if the endpoint value is `⊤`, both sides are `⊤`; otherwise all terms are finite,
-- so rewrite them as real casts and use ordinary field algebra.
private theorem scaledRay_eq_quotient_add_base
    (f : H → Set.Ioi (⊥ : EReal)) {x : H} (hx : x ∈ effectiveDomain f) (y : H)
    (α : Set.Ioi (0 : ℝ)) :
    (f (x + (α : ℝ) • y) : EReal) / (α : ℝ) =
      directionalDifferenceQuotient f x y α + ((f x : EReal) / (α : ℝ)) := by
  -- Split on whether the endpoint on the ray is finite.
  by_cases htop : (f (x + (α : ℝ) • y) : EReal) = ⊤
  · rw [directionalDifferenceQuotient, htop]
    have hx_top : (f x : EReal) ≠ ⊤ := ne_of_lt ((mem_effectiveDomain_iff).mp hx)
    have hx_bot : (f x : EReal) ≠ ⊥ := by
      exact ne_of_gt (show (⊥ : EReal) < (f x : EReal) from (f x).2)
    have hα_pos : (0 : EReal) < ((α : ℝ) : EReal) := by
      exact_mod_cast α.2
    have hα_ne_top : ((α : ℝ) : EReal) ≠ ⊤ := ne_of_lt (EReal.coe_lt_top _)
    rw [EReal.top_sub hx_top, EReal.top_div_of_pos_ne_top hα_pos hα_ne_top,
      ← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_div]
    simp
  · have hx_top : (f x : EReal) ≠ ⊤ := ne_of_lt ((mem_effectiveDomain_iff).mp hx)
    have hx_bot : (f x : EReal) ≠ ⊥ := by
      exact ne_of_gt (show (⊥ : EReal) < (f x : EReal) from (f x).2)
    have hxy_bot : (f (x + (α : ℝ) • y) : EReal) ≠ ⊥ := by
      exact ne_of_gt (show (⊥ : EReal) < (f (x + (α : ℝ) • y) : EReal) from
        (f (x + (α : ℝ) • y)).2)
    have hα_ne : (α : ℝ) ≠ 0 := ne_of_gt α.2
    rw [directionalDifferenceQuotient, ← EReal.coe_toReal htop hxy_bot,
      ← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_div, ← EReal.coe_div, ← EReal.coe_sub,
      ← EReal.coe_div, ← EReal.coe_add]
    congr 1
    field_simp [hα_ne]
    ring

/-- An increment from an effective-domain point is bounded by the recession
value in its direction. -/
-- Proof sketch: this is immediate from the defining supremum formula for the recession function.
private theorem increment_le_recession_of_mem_domain
    (f : H → Set.Ioi (⊥ : EReal)) (hf : f ∈ Γ₀(H))
    {z : H} (hz : z ∈ effectiveDomain f) (y : H) :
    ((f (z + y) : EReal) - (f z : EReal)) ≤
      (recession f hf.2.nonempty y : EReal) := by
  -- The translated increment is one of the image points whose supremum defines the recession value.
  rw [recession_apply]
  exact (isLUB_sSup _).1 ⟨z, hz, rfl⟩

/-- A finite recession value keeps every integer ray point in the effective
domain and bounds its real increment by the integer step times that value. -/
-- Proof sketch: induct on the integer step, use the recession-function increment bound to keep the
-- next point finite, convert the one-step `EReal` inequality to a real inequality, and telescope.
private theorem integerRay_mem_domain_and_bound
    (f : H → Set.Ioi (⊥ : EReal)) (hf : f ∈ Γ₀(H))
    {x : H} (hx : x ∈ effectiveDomain f) (y : H)
    (hrec_top : (recession f hf.2.nonempty y : EReal) ≠ ⊤) :
    ∀ n : ℕ,
      x + ((n : ℕ) : ℝ) • y ∈ effectiveDomain f ∧
        ((f (x + ((n : ℕ) : ℝ) • y) : EReal).toReal - (f x : EReal).toReal) ≤
          (n : ℝ) * (recession f hf.2.nonempty y : EReal).toReal := by
  let r : EReal := (recession f hf.2.nonempty y : EReal)
  have hr_top : r ≠ ⊤ := by
    simpa [r] using hrec_top
  have hr_bot : r ≠ ⊥ := by
    exact ne_of_gt (show (⊥ : EReal) < r from by simpa [r] using (recession f hf.2.nonempty y).2)
  intro n
  induction n with
  | zero =>
      constructor
      · simpa using hx
      · simp [r]
  | succ k ih =>
      rcases ih with ⟨hk_dom, hk_bound⟩
      let zk : H := x + ((k : ℕ) : ℝ) • y
      let zk1 : H := x + ((k + 1 : ℕ) : ℝ) • y
      have hk_top : (f zk : EReal) ≠ ⊤ := by
        exact ne_of_lt ((mem_effectiveDomain_iff).mp hk_dom)
      have hk_bot : (f zk : EReal) ≠ ⊥ := by
        exact ne_of_gt (show (⊥ : EReal) < (f zk : EReal) from (f zk).2)
      have hincr :
          ((f zk1 : EReal) - (f zk : EReal)) ≤ r := by
        -- Reindex the translated increment at the current integer step.
        simpa [r, zk, zk1, Nat.cast_add, add_smul, one_smul, add_assoc, add_left_comm, add_comm]
          using
            (increment_le_recession_of_mem_domain
              (f := f) (hf := hf) (z := zk) hk_dom y)
      have hk1_le_add : (f zk1 : EReal) ≤ r + (f zk : EReal) := by
        exact (EReal.sub_le_iff_le_add (.inl hk_bot) (.inl hk_top)).1 hincr
      have hk1_dom : zk1 ∈ effectiveDomain f := by
        -- Finiteness of the previous point and of the recession value forces finiteness of the
        -- next point on the ray.
        rw [mem_effectiveDomain_iff]
        exact lt_of_le_of_lt hk1_le_add (EReal.add_lt_top hr_top hk_top)
      have hk1_top : (f zk1 : EReal) ≠ ⊤ := by
        exact ne_of_lt ((mem_effectiveDomain_iff).mp hk1_dom)
      have hk1_bot : (f zk1 : EReal) ≠ ⊥ := by
        exact ne_of_gt (show (⊥ : EReal) < (f zk1 : EReal) from (f zk1).2)
      have hstep_real :
          (f zk1 : EReal).toReal - (f zk : EReal).toReal ≤ r.toReal := by
        -- Once both endpoints are finite, the one-step increment comparison becomes an ordinary
        -- real inequality.
        have hsub_eq :
            ((f zk1 : EReal) - (f zk : EReal)) =
              ((((f zk1 : EReal).toReal - (f zk : EReal).toReal : ℝ)) : EReal) := by
          rw [← EReal.coe_toReal hk1_top hk1_bot, ← EReal.coe_toReal hk_top hk_bot,
            ← EReal.coe_sub]
          simp
        have hincr' :
            ((((f zk1 : EReal).toReal - (f zk : EReal).toReal : ℝ)) : EReal) ≤ r := by
          rw [← hsub_eq]
          exact hincr
        rw [← EReal.coe_toReal hr_top hr_bot] at hincr'
        exact EReal.coe_le_coe_iff.mp hincr'
      constructor
      · simpa [zk1] using hk1_dom
      · -- Add the new one-step estimate to the induction hypothesis and telescope.
        have hk1_bound :
            (f zk1 : EReal).toReal - (f x : EReal).toReal ≤
              (k : ℝ) * r.toReal + r.toReal := by
          linarith [hk_bound, hstep_real]
        have hk1_bound' :
            (f zk1 : EReal).toReal - (f x : EReal).toReal ≤
              ((k + 1 : ℕ) : ℝ) * r.toReal := by
          calc
            (f zk1 : EReal).toReal - (f x : EReal).toReal
                ≤ (k : ℝ) * r.toReal + r.toReal := hk1_bound
            _ = ((k + 1 : ℕ) : ℝ) * r.toReal := by
                norm_num [Nat.cast_add]
                ring
        simpa [r, zk1]
          using hk1_bound'

/-- At a positive integer step, the finite real increment is bounded by the
step times the finite recession value. -/
-- Proof sketch: specialize the combined integer-ray induction to the endpoint `x + (n + 1) • y`
-- and keep only the real-valued inequality.
private theorem integerRay_succ_bound
    (f : H → Set.Ioi (⊥ : EReal)) (hf : f ∈ Γ₀(H))
    {x : H} (hx : x ∈ effectiveDomain f) (y : H)
    (hrec_top : (recession f hf.2.nonempty y : EReal) ≠ ⊤) (n : ℕ) :
    ((f (x + ((n + 1 : ℕ) : ℝ) • y) : EReal).toReal - (f x : EReal).toReal) ≤
      ((n + 1 : ℕ) : ℝ) * (recession f hf.2.nonempty y : EReal).toReal := by
  -- This is exactly the second component of the combined integer-ray induction at step `n + 1`.
  simpa using
    (integerRay_mem_domain_and_bound
      (f := f) (hf := hf) (hx := hx) (y := y) hrec_top (n + 1)).2

/-- At a positive integer step, the directional difference quotient is bounded
by the recession value. -/
-- Proof sketch: in the finite branch for the recession value, every one-step translated increment
-- along the ray is bounded by that finite value, so an induction keeps the whole integer ray inside
-- the effective domain and yields the telescoping estimate from the ray comparison.
private theorem integerQuotient_le_recession
    (f : H → Set.Ioi (⊥ : EReal)) (hf : f ∈ Γ₀(H))
    {x : H} (hx : x ∈ effectiveDomain f) (y : H) (n : ℕ) :
    directionalDifferenceQuotient f x y
      ⟨(n + 1 : ℝ), by
        change (0 : ℝ) < (n + 1 : ℝ)
        exact_mod_cast Nat.succ_pos n⟩ ≤
      (recession f hf.2.nonempty y : EReal) := by
  let a : Set.Ioi (0 : ℝ) :=
    ⟨(n + 1 : ℝ), by
      change (0 : ℝ) < (n + 1 : ℝ)
      exact_mod_cast Nat.succ_pos n⟩
  let r : EReal := (recession f hf.2.nonempty y : EReal)
  by_cases hrec_top : r = ⊤
  · -- If the recession value is `⊤`, the comparison is immediate.
    have hrec_top' : (recession f hf.2.nonempty y : EReal) = ⊤ := by
      simpa [r] using hrec_top
    rw [hrec_top']
    exact le_top
  · have hr_bot : r ≠ ⊥ := by
      exact ne_of_gt (show (⊥ : EReal) < r from by simpa [r] using (recession f hf.2.nonempty y).2)
    have hrec_top' : (recession f hf.2.nonempty y : EReal) ≠ ⊤ := by
      simpa [r] using hrec_top
    have hrec_bot' : (recession f hf.2.nonempty y : EReal) ≠ ⊥ := by
      simpa [r] using hr_bot
    have ha_dom : x + (a : ℝ) • y ∈ effectiveDomain f := by
      -- The integer-ray induction also supplies finiteness of the endpoint.
      simpa [a] using
        (integerRay_mem_domain_and_bound
          (f := f) (hf := hf) (hx := hx) (y := y) hrec_top' (n + 1)).1
    have hquot :=
      directionalDifferenceQuotient_eq_coe_toReal_of_mem_effectiveDomain
        (f := f) (x := x) (y := y) hx a ha_dom
    rw [hquot, ← EReal.coe_toReal hrec_top' hrec_bot']
    apply EReal.coe_le_coe_iff.mpr
    -- Divide the telescoping estimate by the positive integer parameter.
    refine (div_le_iff₀ a.2).2 ?_
    have htel :
        (f (x + (a : ℝ) • y) : EReal).toReal - (f x : EReal).toReal ≤
          (recession f hf.2.nonempty y : EReal).toReal * (a : ℝ) := by
      simpa [a, mul_comm] using
        (integerRay_succ_bound
          (f := f) (hf := hf) (hx := hx) (y := y) hrec_top' n)
    linarith

/-- At every positive step, the directional difference quotient from an
effective-domain point is bounded by the recession value. -/
-- Proof sketch: compare an arbitrary positive scalar with the next larger positive integer and use
-- monotonicity of the directional difference quotient together with the integer-ray estimate.
private theorem quotient_le_recession
    (f : H → Set.Ioi (⊥ : EReal)) (hf : f ∈ Γ₀(H))
    {x : H} (hx : x ∈ effectiveDomain f) (y : H) (α : Set.Ioi (0 : ℝ)) :
    directionalDifferenceQuotient f x y α ≤
      (recession f hf.2.nonempty y : EReal) := by
  let n : ℕ := Nat.ceil (α : ℝ)
  let β : Set.Ioi (0 : ℝ) :=
    ⟨((n + 1 : ℕ) : ℝ), by
      show (0 : ℝ) < ((n + 1 : ℕ) : ℝ)
      positivity⟩
  have hαβ : (α : ℝ) ≤ (β : ℝ) := by
    calc
      (α : ℝ) ≤ (n : ℝ) := Nat.le_ceil (α : ℝ)
      _ ≤ ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_succ n
  -- Compare first with the larger integer parameter, then invoke the integer-ray bound there.
  exact le_trans
    ((directionalDifferenceQuotient_monotone f hf.2 hx y) hαβ)
    (by
      simpa [β] using
        (integerQuotient_le_recession
          (f := f) (hf := hf) (hx := hx) (y := y) n))

/-- A directional difference quotient from an effective-domain point is infinite
if its endpoint lies outside the effective domain. -/
-- Proof sketch: outside the effective domain the endpoint value is exactly `⊤`, so the quotient
-- definition collapses to `⊤` after subtracting the finite base value and dividing by a positive
-- finite scalar.
private theorem quotient_eq_top_of_endpoint_outside_domain
    (f : H → Set.Ioi (⊥ : EReal)) {x : H} (hx : x ∈ effectiveDomain f) (y : H)
    (β : Set.Ioi (0 : ℝ)) (hβ : x + (β : ℝ) • y ∉ effectiveDomain f) :
    directionalDifferenceQuotient f x y β = ⊤ := by
  have hx_top : (f x : EReal) ≠ ⊤ := ne_of_lt ((mem_effectiveDomain_iff).mp hx)
  have hxy_top : (f (x + (β : ℝ) • y) : EReal) = ⊤ := by
    refine le_antisymm le_top ?_
    exact not_lt.mp (by simpa [mem_effectiveDomain_iff] using hβ)
  have hβ_pos : (0 : EReal) < ((β : ℝ) : EReal) := by
    exact_mod_cast β.2
  have hβ_ne_top : ((β : ℝ) : EReal) ≠ ⊤ := ne_of_lt (EReal.coe_lt_top _)
  -- Unfold the quotient and collapse the non-finite endpoint branch.
  rw [directionalDifferenceQuotient, hxy_top, EReal.top_sub hx_top,
    EReal.top_div_of_pos_ne_top hβ_pos hβ_ne_top]

/-- At finite endpoints, Jensen's inequality bounds the increment to the
convex combination by the directional quotient plus a scaled base correction. -/
-- Proof sketch: use Jensen convexity for the combination
-- `(1 - 1 / β) • z + (1 / β) • (x + β • y)`, prove that the combination still lies in the
-- effective domain, and then convert both sides to real quotients using `toReal`.
private theorem convexCombination_increment_le_quotient_add_base
    (f : H → Set.Ioi (⊥ : EReal)) (hf : f ∈ Γ₀(H))
    {x : H} (hx : x ∈ effectiveDomain f) {z : H} (hz : z ∈ effectiveDomain f) (y : H)
    {β : ℝ} (hβ : 1 < β) (hxy : x + β • y ∈ effectiveDomain f) :
    ((f ((1 - 1 / β) • z + (1 / β) • (x + β • y)) : EReal) - (f z : EReal)) ≤
      directionalDifferenceQuotient f x y ⟨β, lt_trans zero_lt_one hβ⟩ +
        (((f x : EReal) - (f z : EReal)) / β) := by
  let w : H := (1 - 1 / β) • z + (1 / β) • (x + β • y)
  have hβ_pos : 0 < β := lt_trans zero_lt_one hβ
  have hβ_ne : β ≠ 0 := ne_of_gt hβ_pos
  have hinv_lt_one : (1 / β : ℝ) < 1 := by
    simpa using (one_div_lt_one_div hβ_pos zero_lt_one).2 hβ
  have hcoeff1 : (1 - 1 / β : EReal) = (((1 - 1 / β : ℝ)) : EReal) := by
    norm_num [div_eq_mul_inv, EReal.coe_inv]
  have hcoeff2 : (1 / β : EReal) = (((1 / β : ℝ)) : EReal) := by
    norm_num [div_eq_mul_inv, EReal.coe_inv]
  have hineq :
      (f w : EReal) ≤
        (1 - 1 / β : EReal) * (f z : EReal) +
          (1 / β : EReal) * (f (x + β • y) : EReal) := by
    -- Apply Jensen convexity at the two finite endpoints from the ray comparison.
    have hineq0 := hf.2.ineq hxy hz (one_div_pos.mpr hβ_pos) hinv_lt_one
    have hsub : (1 - ((1 / β : ℝ) : EReal)) = ((1 - 1 / β : ℝ) : EReal) := by
      rw [EReal.coe_sub]
      norm_num
    rw [hcoeff1, hcoeff2]
    simpa only [w, add_comm, hsub] using hineq0
  have hz_top : (f z : EReal) ≠ ⊤ := ne_of_lt ((mem_effectiveDomain_iff).mp hz)
  have hz_bot : (f z : EReal) ≠ ⊥ := by
    exact ne_of_gt (show (⊥ : EReal) < (f z : EReal) from (f z).2)
  have hx_top : (f x : EReal) ≠ ⊤ := ne_of_lt ((mem_effectiveDomain_iff).mp hx)
  have hx_bot : (f x : EReal) ≠ ⊥ := by
    exact ne_of_gt (show (⊥ : EReal) < (f x : EReal) from (f x).2)
  have hxy_top : (f (x + β • y) : EReal) ≠ ⊤ := ne_of_lt ((mem_effectiveDomain_iff).mp hxy)
  have hxy_bot : (f (x + β • y) : EReal) ≠ ⊥ := by
    exact ne_of_gt (show (⊥ : EReal) < (f (x + β • y) : EReal) from
      (f (x + β • y)).2)
  have hterm1_ne_top : (1 - 1 / β : EReal) * (f z : EReal) ≠ ⊤ := by
    rw [hcoeff1, ← EReal.coe_toReal hz_top hz_bot, ← EReal.coe_mul]
    exact ne_of_lt (EReal.coe_lt_top _)
  have hterm1_ne_bot : (1 - 1 / β : EReal) * (f z : EReal) ≠ ⊥ := by
    rw [hcoeff1, ← EReal.coe_toReal hz_top hz_bot, ← EReal.coe_mul]
    exact EReal.coe_ne_bot _
  have hterm2_ne_top : (1 / β : EReal) * (f (x + β • y) : EReal) ≠ ⊤ := by
    rw [hcoeff2, ← EReal.coe_toReal hxy_top hxy_bot, ← EReal.coe_mul]
    exact ne_of_lt (EReal.coe_lt_top _)
  have hterm2_ne_bot : (1 / β : EReal) * (f (x + β • y) : EReal) ≠ ⊥ := by
    rw [hcoeff2, ← EReal.coe_toReal hxy_top hxy_bot, ← EReal.coe_mul]
    exact EReal.coe_ne_bot _
  have hsum_ne_top :
      (1 - 1 / β : EReal) * (f z : EReal) + (1 / β : EReal) * (f (x + β • y) : EReal) ≠ ⊤ :=
    EReal.add_ne_top hterm1_ne_top hterm2_ne_top
  have hw_dom : w ∈ effectiveDomain f := by
    -- The convex bound is finite because both endpoints are finite, so the combination is finite.
    rw [mem_effectiveDomain_iff]
    exact lt_of_le_of_lt hineq (lt_of_le_of_ne le_top hsum_ne_top)
  have hw_top : (f w : EReal) ≠ ⊤ := ne_of_lt ((mem_effectiveDomain_iff).mp hw_dom)
  have hw_bot : (f w : EReal) ≠ ⊥ := by
    exact ne_of_gt (show (⊥ : EReal) < (f w : EReal) from (f w).2)
  have hsum_toReal :
      (((1 - 1 / β : EReal) * (f z : EReal)) +
          (1 / β : EReal) * (f (x + β • y) : EReal)).toReal =
        (1 - 1 / β) * (f z : EReal).toReal +
          (1 / β) * (f (x + β • y) : EReal).toReal := by
    rw [EReal.toReal_add hterm1_ne_top hterm1_ne_bot hterm2_ne_top hterm2_ne_bot,
      EReal.toReal_mul, EReal.toReal_mul, hcoeff1, hcoeff2, EReal.toReal_coe, EReal.toReal_coe]
  have hineq_real :
      (f w : EReal).toReal ≤
        (1 - 1 / β) * (f z : EReal).toReal +
          (1 / β) * (f (x + β • y) : EReal).toReal := by
    have hineq_toReal := EReal.toReal_le_toReal hineq hw_bot hsum_ne_top
    rw [hsum_toReal] at hineq_toReal
    exact hineq_toReal
  have hreal :
      (f w : EReal).toReal - (f z : EReal).toReal ≤
        (((f (x + β • y) : EReal).toReal - (f z : EReal).toReal) / β) := by
    refine (le_div_iff₀ hβ_pos).2 ?_
    have haux' :
        β * (f w : EReal).toReal ≤
          β * ((1 - 1 / β) * (f z : EReal).toReal +
            (1 / β) * (f (x + β • y) : EReal).toReal) := by
      exact mul_le_mul_of_nonneg_left hineq_real hβ_pos.le
    have hmul :
        β * ((f w : EReal).toReal - (f z : EReal).toReal) ≤
          (f (x + β • y) : EReal).toReal - (f z : EReal).toReal := by
      have haux :
          β * (f w : EReal).toReal ≤
            (β - 1) * (f z : EReal).toReal + (f (x + β • y) : EReal).toReal := by
        calc
          β * (f w : EReal).toReal ≤
              β * ((1 - 1 / β) * (f z : EReal).toReal +
                (1 / β) * (f (x + β • y) : EReal).toReal) := haux'
          _ = (β - 1) * (f z : EReal).toReal + (f (x + β • y) : EReal).toReal := by
              field_simp [hβ_ne]
      nlinarith [haux]
    simpa [mul_comm, mul_left_comm, mul_assoc, sub_eq_add_neg] using hmul
  have hbase :
      (((f x : EReal) - (f z : EReal)) / β) =
        ((((f x : EReal).toReal - (f z : EReal).toReal) / β : ℝ) : EReal) := by
    rw [← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_toReal hz_top hz_bot,
      ← EReal.coe_sub, ← EReal.coe_div]
    simp
  have hleft :
      ((f w : EReal) - (f z : EReal)) =
        ((((f w : EReal).toReal - (f z : EReal).toReal : ℝ)) : EReal) := by
    rw [← EReal.coe_toReal hw_top hw_bot, ← EReal.coe_toReal hz_top hz_bot, ← EReal.coe_sub]
    simp
  have hright_real :
      (f w : EReal).toReal - (f z : EReal).toReal ≤
        (((f (x + β • y) : EReal).toReal - (f x : EReal).toReal) / β) +
          (((f x : EReal).toReal - (f z : EReal).toReal) / β) := by
    calc
      (f w : EReal).toReal - (f z : EReal).toReal
          ≤ (((f (x + β • y) : EReal).toReal - (f z : EReal).toReal) / β) := hreal
      _ = (((f (x + β • y) : EReal).toReal - (f x : EReal).toReal) / β) +
            (((f x : EReal).toReal - (f z : EReal).toReal) / β) := by
            field_simp [hβ_ne]
            ring
  -- Rewrite both sides as real casts and close the inequality in `ℝ`.
  rw [hleft,
    directionalDifferenceQuotient_eq_coe_toReal_of_mem_effectiveDomain
      (f := f) (x := x) (y := y) hx ⟨β, lt_trans zero_lt_one hβ⟩ hxy,
    hbase, ← EReal.coe_add]
  exact EReal.coe_le_coe_iff.mpr hright_real

/-- The perturbed increment is bounded above by the directional quotient plus
the scaled difference of the finite base values. -/
-- Proof sketch: rewrite the translated point as the convex combination from the ray comparison, use
-- the Jensen inequality on the finite branch for `x + β • y`, and convert the resulting finite
-- `EReal` inequality into the corresponding real quotient estimate.
private theorem perturbed_increment_le_quotient_add_base
    (f : H → Set.Ioi (⊥ : EReal)) (hf : f ∈ Γ₀(H))
    {x : H} (hx : x ∈ effectiveDomain f) {z : H} (hz : z ∈ effectiveDomain f) (y : H)
    {β : ℝ} (hβ : 1 < β) :
    ((f (z + (y + β⁻¹ • (x - z))) : EReal) - (f z : EReal)) ≤
      directionalDifferenceQuotient f x y ⟨β, lt_trans zero_lt_one hβ⟩ +
        (((f x : EReal) - (f z : EReal)) / β) := by
  by_cases hxy : x + β • y ∈ effectiveDomain f
  · -- On the finite branch, rewrite the translated point into the convex-combination form from
    -- the ray comparison and use the dedicated Jensen-to-quotient adapter.
    rw [translated_increment_argument_eq x z y (ne_of_gt (lt_trans zero_lt_one hβ))]
    exact
      convexCombination_increment_le_quotient_add_base
        (f := f) (hf := hf) (hx := hx) (hz := hz) (y := y) hβ hxy
  · have hx_top : (f x : EReal) ≠ ⊤ := ne_of_lt ((mem_effectiveDomain_iff).mp hx)
    have hx_bot : (f x : EReal) ≠ ⊥ := by
      exact ne_of_gt (show (⊥ : EReal) < (f x : EReal) from (f x).2)
    have hz_top : (f z : EReal) ≠ ⊤ := ne_of_lt ((mem_effectiveDomain_iff).mp hz)
    have hz_bot : (f z : EReal) ≠ ⊥ := by
      exact ne_of_gt (show (⊥ : EReal) < (f z : EReal) from (f z).2)
    have hbase_ne_bot : (((f x : EReal) - (f z : EReal)) / β) ≠ ⊥ := by
      rw [← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_toReal hz_top hz_bot,
        ← EReal.coe_sub, ← EReal.coe_div]
      exact EReal.coe_ne_bot _
    have hdq_top :
        directionalDifferenceQuotient f x y ⟨β, lt_trans zero_lt_one hβ⟩ = ⊤ := by
      exact
        quotient_eq_top_of_endpoint_outside_domain
          (f := f) (x := x) hx y ⟨β, lt_trans zero_lt_one hβ⟩ hxy
    -- Outside the effective domain, the quotient side is `⊤`, so the estimate is immediate.
    rw [hdq_top, EReal.top_add_of_ne_bot hbase_ne_bot]
    exact le_top

/-- An increment based at one effective-domain point is bounded by the
supremum of directional quotients based at another. -/
-- Proof sketch: apply the previous convexity bound along the cofinal sequence `βₙ = n + 2`,
-- compare liminfs using lower semicontinuity at `y`, and let the base-point error vanish.
private theorem increment_le_sSup_quotient
    (f : H → Set.Ioi (⊥ : EReal)) (hf : f ∈ Γ₀(H))
    {x : H} (hx : x ∈ effectiveDomain f) {z : H} (hz : z ∈ effectiveDomain f) (y : H) :
    ((f (z + y) : EReal) - (f z : EReal)) ≤
      sSup (Set.range (directionalDifferenceQuotient f x y)) := by
  let s : EReal := sSup (Set.range (directionalDifferenceQuotient f x y))
  let u : ℕ → H := fun n ↦ y + ((1 / (n + 2 : ℝ)) : ℝ) • (x - z)
  let e : ℕ → EReal := fun n ↦
    (((((f x : EReal).toReal - (f z : EReal).toReal) / (n + 2 : ℝ) : ℝ)) : EReal)
  let g : H → EReal := fun v ↦ (f (z + v) : EReal) - (f z : EReal)
  have hrecip : Filter.Tendsto (fun n : ℕ ↦ (1 / (n + 2 : ℝ))) Filter.atTop
      (nhds (0 : ℝ)) := by
    have hbase :
        Filter.Tendsto (fun n : ℕ ↦ (1 / (n + 1 : ℝ)) : ℕ → ℝ) Filter.atTop
          (nhds (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hshift : Filter.Tendsto (fun n : ℕ ↦ n + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_add_atTop_nat 1
    convert (hbase.comp hshift) using 1
    ext n
    simp [Function.comp]
    ring
  have hu : Filter.Tendsto u Filter.atTop (nhds y) := by
    have hzero :
        Filter.Tendsto (fun n : ℕ ↦ ((1 / (n + 2 : ℝ)) : ℝ) • (x - z)) Filter.atTop
          (nhds ((0 : ℝ) • (x - z))) := by
      simpa [u] using hrecip.smul_const (x - z)
    have hconst : Filter.Tendsto (fun _ : ℕ ↦ y) Filter.atTop (nhds y) := tendsto_const_nhds
    simpa [u] using hconst.add hzero
  have he : Filter.Tendsto e Filter.atTop (nhds (0 : EReal)) := by
    have hx_top : (f x : EReal) ≠ ⊤ := ne_of_lt ((mem_effectiveDomain_iff).mp hx)
    have hx_bot : (f x : EReal) ≠ ⊥ := by
      exact ne_of_gt (show (⊥ : EReal) < (f x : EReal) from (f x).2)
    have hz_top : (f z : EReal) ≠ ⊤ := ne_of_lt ((mem_effectiveDomain_iff).mp hz)
    have hz_bot : (f z : EReal) ≠ ⊥ := by
      exact ne_of_gt (show (⊥ : EReal) < (f z : EReal) from (f z).2)
    have hreal :
        Filter.Tendsto
          (fun n : ℕ ↦ (((f x : EReal).toReal - (f z : EReal).toReal) / (n + 2 : ℝ) : ℝ))
          Filter.atTop (nhds (0 : ℝ)) := by
      simpa [div_eq_mul_inv, mul_zero] using
        (tendsto_const_nhds.mul hrecip)
    simpa [e] using (EReal.tendsto_coe.2 hreal)
  have hg_liminf :
      g y ≤ Filter.liminf (fun n : ℕ ↦ g (u n)) Filter.atTop := by
    -- Lower semicontinuity transfers the value at `y` to the liminf along the cofinal sequence.
    calc
      g y ≤ Filter.liminf g (nhds y) := (translated_increment_lowerSemicontinuous f hf.1 hz).le_liminf y
      _ ≤ Filter.liminf (fun n : ℕ ↦ g (u n)) Filter.atTop := hu.liminf_le_liminf_comp
  have hx_top : (f x : EReal) ≠ ⊤ := ne_of_lt ((mem_effectiveDomain_iff).mp hx)
  have hx_bot : (f x : EReal) ≠ ⊥ := by
    exact ne_of_gt (show (⊥ : EReal) < (f x : EReal) from (f x).2)
  have hz_top : (f z : EReal) ≠ ⊤ := ne_of_lt ((mem_effectiveDomain_iff).mp hz)
  have hz_bot : (f z : EReal) ≠ ⊥ := by
    exact ne_of_gt (show (⊥ : EReal) < (f z : EReal) from (f z).2)
  have hpointwise :
      ∀ n : ℕ, g (u n) ≤ s + e n := by
    intro n
    have hβ_pos : (0 : ℝ) < (n + 2 : ℝ) := by
      positivity
    have hβ : 1 < (n + 2 : ℝ) := by
      nlinarith
    let βn : Set.Ioi (0 : ℝ) := ⟨(n + 2 : ℝ), hβ_pos⟩
    have hstep :=
      perturbed_increment_le_quotient_add_base
        (f := f) (hf := hf) (hx := hx) (hz := hz) (y := y) (β := n + 2) hβ
    have hbase_eq : (((f x : EReal) - (f z : EReal)) / (n + 2 : ℝ)) = e n := by
      dsimp [e]
      rw [show ((f x : EReal) - (f z : EReal)) =
          ((((f x : EReal).toReal - (f z : EReal).toReal : ℝ)) : EReal) by
            rw [← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_toReal hz_top hz_bot,
              ← EReal.coe_sub]
            simp]
      simpa [Nat.cast_add] using
        (EReal.coe_div
          (((f x : EReal).toReal - (f z : EReal).toReal))
          (((n : ℕ) : ℝ) + 2)).symm
    have hs : directionalDifferenceQuotient f x y βn ≤ s := by
      exact le_sSup ⟨βn, rfl⟩
    -- Each fixed-`βₙ` bound is dominated by the supremum because the quotient is itself a range
    -- point of the family.
    rw [hbase_eq] at hstep
    simpa [g, u, s, βn, sub_eq_add_neg] using le_trans hstep (add_le_add hs le_rfl)
  have hlim_le :
      Filter.liminf (fun n : ℕ ↦ g (u n)) Filter.atTop ≤
        Filter.liminf (fun n : ℕ ↦ s + e n) Filter.atTop := by
    exact Filter.liminf_le_liminf (Filter.Eventually.of_forall hpointwise)
  have hs_tendsto :
      Filter.Tendsto (fun n : ℕ ↦ s + e n) Filter.atTop (nhds (s + 0)) := by
    have hadd :
        ContinuousAt (fun p : EReal × EReal ↦ p.1 + p.2) (s, 0) :=
      EReal.continuousAt_add (.inr (EReal.coe_ne_bot 0)) (.inr (EReal.coe_ne_top 0))
    exact hadd.tendsto.comp
      ((tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ ↦ s) Filter.atTop (nhds s)).prodMk_nhds he)
  -- Taking liminfs and using the vanishing error term gives the target translated-increment bound.
  calc
    ((f (z + y) : EReal) - (f z : EReal)) = g y := rfl
    _ ≤ Filter.liminf (fun n : ℕ ↦ g (u n)) Filter.atTop := hg_liminf
    _ ≤ Filter.liminf (fun n : ℕ ↦ s + e n) Filter.atTop := hlim_le
    _ = s + 0 := hs_tendsto.liminf_eq
    _ = s := by simp [s]

/-- The recession value of a member of `Γ₀(H)` is the supremum of the positive-step
directional difference quotients from any effective-domain point. -/
-- Compare translated increments and positive-step quotients in both directions.
theorem recessionFunction_eq_sSup_directionalDifferenceQuotient
    (f : H → Set.Ioi (⊥ : EReal)) (hf : f ∈ Γ₀(H))
    {x : H} (hx : x ∈ effectiveDomain f) (y : H) :
    (recession f hf.2.nonempty y : EReal) =
      sSup (Set.range (directionalDifferenceQuotient f x y)) := by
  apply le_antisymm
  · -- Bound each translated increment by the supremum of the directional quotients.
    rw [recession_eq_iSup_increment]
    refine iSup_le ?_
    intro z
    -- Each translated increment in the defining supremum is bounded by the common quotient
    -- supremum, so the indexed supremum is as well.
    exact increment_le_sSup_quotient
      (f := f) (hf := hf) (hx := hx) (hz := z.2) y
  · -- The reverse inequality is now reduced to the all-positive-scalar quotient bound.
    rw [sSup_le_iff]
    intro z hz
    rcases hz with ⟨α, rfl⟩
    exact quotient_le_recession (f := f) (hf := hf) (hx := hx) y α

/-- At an effective-domain base point, the directional difference quotients of a
member of `Γ₀(H)` converge to its recession value as the positive step tends to infinity. -/
-- Monotone convergence identifies the limit with the supremum of the directional quotients.
theorem tendsto_directionalDifferenceQuotient_to_recessionFunction
    (f : H → Set.Ioi (⊥ : EReal)) (hf : f ∈ Γ₀(H))
    {x : H} (hx : x ∈ effectiveDomain f) (y : H) :
    Filter.Tendsto (directionalDifferenceQuotient f x y) Filter.atTop
      (nhds ((recession f hf.2.nonempty y : EReal))) := by
  -- Once clause (iv) identifies the limit point, the monotone-convergence statement of the directional quotients transports directly to the recession-function value.
  rw [recessionFunction_eq_sSup_directionalDifferenceQuotient
    (f := f) (hf := hf) (hx := hx) y]
  exact tendsto_directionalDifferenceQuotient_to_sSup (f := f) (hf := hf) (hx := hx) y

/-- For a member of `Γ₀(H)`, the scaled values `f (x + α • y) / α` from an
effective-domain point `x` converge to the recession value in direction `y` as `α → +∞`. -/
-- Proof sketch: rewrite the scaled values as the directional difference quotient plus the constant
-- term `f x / α`, then combine clause (ii) with the fact that `f x / α → 0` as `α → +∞`.
theorem tendsto_scaled_ray_values_to_recessionFunction
    (f : H → Set.Ioi (⊥ : EReal)) (hf : f ∈ Γ₀(H))
    {x : H} (hx : x ∈ effectiveDomain f) (y : H) :
    Filter.Tendsto
      (fun α : Set.Ioi (0 : ℝ) ↦ (f (x + (α : ℝ) • y) : EReal) / (α : ℝ))
      Filter.atTop (nhds ((recession f hf.2.nonempty y : EReal))) := by
  have hx_top : (f x : EReal) ≠ ⊤ := ne_of_lt ((mem_effectiveDomain_iff).mp hx)
  have hx_bot : (f x : EReal) ≠ ⊥ := by
    exact ne_of_gt (show (⊥ : EReal) < (f x : EReal) from (f x).2)
  have hbase :
      Filter.Tendsto (fun α : Set.Ioi (0 : ℝ) ↦ (f x : EReal) / (α : ℝ))
        Filter.atTop (nhds (0 : EReal)) := by
    -- The fixed base-point term is a finite real cast divided by `α`, so it vanishes at `+∞`.
    simpa [EReal.coe_toReal hx_top hx_bot] using
      ereal_coe_div_tendsto_zero_atTop ((f x : EReal).toReal)
  have hsum :
      Filter.Tendsto
        (fun α : Set.Ioi (0 : ℝ) ↦
          directionalDifferenceQuotient f x y α + (f x : EReal) / (α : ℝ))
        Filter.atTop
        (nhds (((recession f hf.2.nonempty y : EReal)) + 0)) := by
    have hadd :
        ContinuousAt (fun p : EReal × EReal ↦ p.1 + p.2)
          (((recession f hf.2.nonempty y : EReal), 0)) :=
      EReal.continuousAt_add (.inr (EReal.coe_ne_bot 0)) (.inr (EReal.coe_ne_top 0))
    -- Clause (ii) controls the quotient part, and the base-point correction tends to zero.
    exact hadd.tendsto.comp
      ((tendsto_directionalDifferenceQuotient_to_recessionFunction
        (f := f) (hf := hf) (hx := hx) y).prodMk_nhds hbase)
  -- Rewrite the scaled ray into the quotient-plus-error form from the ray comparison.
  rw [funext (fun α : Set.Ioi (0 : ℝ) ↦
    scaledRay_eq_quotient_add_base
      (f := f) (hx := hx) y α)]
  simpa using hsum

/-- If a member of `Γ₀(H)` is bounded below by a real constant, then its recession
function is nonnegative in every direction. -/
-- Proof sketch: use clause (iii) and compare `f (x + α • y) / α` with a lower bound divided by
-- `α`, whose limit at `+∞` is `0`.
theorem recessionFunction_nonneg_of_bddBelow
    (f : H → Set.Ioi (⊥ : EReal)) (hf : f ∈ Γ₀(H))
    (hbounded : ∃ m : ℝ, ∀ z : H, (m : EReal) ≤ (f z : EReal)) :
    ∀ y : H, 0 ≤ (recession f hf.2.nonempty y : EReal) := by
  rcases hf.2.nonempty with ⟨x, hx⟩
  rcases hbounded with ⟨m, hm⟩
  intro y
  have hleft :
      Filter.Tendsto (fun α : Set.Ioi (0 : ℝ) ↦ ((m : EReal) / (α : ℝ)))
        Filter.atTop (nhds (0 : EReal)) :=
    ereal_coe_div_tendsto_zero_atTop m
  have hright :
      Filter.Tendsto
        (fun α : Set.Ioi (0 : ℝ) ↦ (f (x + (α : ℝ) • y) : EReal) / (α : ℝ))
        Filter.atTop
        (nhds ((recession f hf.2.nonempty y : EReal))) :=
    tendsto_scaled_ray_values_to_recessionFunction (f := f) (hf := hf) (hx := hx) y
  have hpointwise :
      ∀ α : Set.Ioi (0 : ℝ),
        ((m : EReal) / (α : ℝ)) ≤ (f (x + (α : ℝ) • y) : EReal) / (α : ℝ) := by
    intro α
    have hα_pos : (0 : EReal) < ((α : ℝ) : EReal) := by
      exact_mod_cast α.2
    have hα_ne_top : ((α : ℝ) : EReal) ≠ ⊤ := ne_of_lt (EReal.coe_lt_top _)
    have hα_ne_bot : ((α : ℝ) : EReal) ≠ ⊥ := EReal.coe_ne_bot _
    have hα_ne_zero : ((α : ℝ) : EReal) ≠ 0 := by
      exact_mod_cast (ne_of_gt α.2)
    rw [EReal.le_div_iff_mul_le hα_pos hα_ne_top]
    rw [EReal.div_mul_cancel (a := (m : EReal)) hα_ne_bot hα_ne_top hα_ne_zero]
    exact hm _
  exact le_of_tendsto_of_tendsto' hleft hright hpointwise

/-- When two members of `Γ₀(H)` have intersecting effective domains, the recession
function of their pointwise sum is the pointwise sum of their recession functions. -/
-- Proof sketch: evaluate both sides by clause (iii) at a common effective-domain point, then use
-- pointwise additivity of the scaled ray values before passing to the limit.
theorem recessionFunction_add
    (f g : H → Set.Ioi (⊥ : EReal))
    (hf : f ∈ Γ₀(H)) (hg : g ∈ Γ₀(H))
    (hdom : (effectiveDomain f ∩ effectiveDomain g).Nonempty) :
    (fun y : H ↦
      (recession (pointwiseAdd f g)
        (effectiveDomain_add_nonempty_of_inter_nonempty f g hdom) y :
        EReal)) =
      fun y : H ↦
        (recession f hf.2.nonempty y : EReal) +
          (recession g hg.2.nonempty y : EReal) := by
  rcases hdom with ⟨x, hx, hxg⟩
  have hsum_mem : pointwiseAdd f g ∈ Γ₀(H) :=
    pointwiseAdd_mem_gammaZero f g hf hg ⟨x, hx, hxg⟩
  have hx_sum : x ∈ effectiveDomain (pointwiseAdd f g) := by
    exact (mem_effectiveDomain_pointwiseAdd_iff f g x).2 ⟨hx, hxg⟩
  funext y
  have hleft :
      Filter.Tendsto
        (fun α : Set.Ioi (0 : ℝ) ↦
          (pointwiseAdd f g (x + (α : ℝ) • y) : EReal) / (α : ℝ))
        Filter.atTop
        (nhds
          ((recession (pointwiseAdd f g)
            (effectiveDomain_add_nonempty_of_inter_nonempty f g ⟨x, hx, hxg⟩) y :
            EReal))) := by
    -- Clause (iii) applied to `f + g` gives the left-hand limit.
    exact
      tendsto_scaled_ray_values_to_recessionFunction
        (f := pointwiseAdd f g) (hf := hsum_mem) (hx := hx_sum) y
  have hright :
      Filter.Tendsto
        (fun α : Set.Ioi (0 : ℝ) ↦
          (f (x + (α : ℝ) • y) : EReal) / (α : ℝ) +
            (g (x + (α : ℝ) • y) : EReal) / (α : ℝ))
        Filter.atTop
        (nhds
          ((recession f hf.2.nonempty y : EReal) +
            (recession g hg.2.nonempty y : EReal))) := by
    have hrec_f_bot : (recession f hf.2.nonempty y : EReal) ≠ ⊥ := by
      exact ne_of_gt (show (⊥ : EReal) < (recession f hf.2.nonempty y : EReal) from
        (recession f hf.2.nonempty y).2)
    have hrec_g_bot : (recession g hg.2.nonempty y : EReal) ≠ ⊥ := by
      exact ne_of_gt (show (⊥ : EReal) < (recession g hg.2.nonempty y : EReal) from
        (recession g hg.2.nonempty y).2)
    have hadd :
        ContinuousAt (fun p : EReal × EReal ↦ p.1 + p.2)
          (((recession f hf.2.nonempty y : EReal),
            (recession g hg.2.nonempty y : EReal))) :=
      EReal.continuousAt_add (.inr hrec_g_bot) (.inl hrec_f_bot)
    -- Clause (iii) for each summand identifies the sum limit, and addition is continuous here.
    exact hadd.tendsto.comp <|
      ((tendsto_scaled_ray_values_to_recessionFunction
          (f := f) (hf := hf) (hx := hx) y).prodMk_nhds
        (tendsto_scaled_ray_values_to_recessionFunction
          (f := g) (hf := hg) (hx := hxg) y))
  have hleft' :
      Filter.Tendsto
        (fun α : Set.Ioi (0 : ℝ) ↦
          (pointwiseAdd f g (x + (α : ℝ) • y) : EReal) / (α : ℝ))
        Filter.atTop
        (nhds
          ((recession f hf.2.nonempty y : EReal) +
            (recession g hg.2.nonempty y : EReal))) := by
    -- The scaled ray of `f + g` is pointwise the sum of the scaled rays of `f` and `g`.
    have hEq :
        (fun α : Set.Ioi (0 : ℝ) ↦
          (pointwiseAdd f g (x + (α : ℝ) • y) : EReal) / (α : ℝ)) =
          fun α : Set.Ioi (0 : ℝ) ↦
            (f (x + (α : ℝ) • y) : EReal) / (α : ℝ) +
              (g (x + (α : ℝ) • y) : EReal) / (α : ℝ) := by
      funext α
      simp only [pointwiseAdd_apply]
      have hα_nonneg : (0 : EReal) ≤ ((α : ℝ) : EReal) := by
        exact EReal.coe_nonneg.mpr α.2.le
      simpa using
        (EReal.add_div_of_nonneg_right
          (a := (f (x + (α : ℝ) • y) : EReal))
          (b := (g (x + (α : ℝ) • y) : EReal))
          (c := ((α : ℝ) : EReal)) hα_nonneg)
    rw [hEq]
    exact hright
  exact tendsto_nhds_unique hleft hleft'

end Linear

section ContinuousLinear

variable {H : Type u} {K : Type v}
variable [SeminormedAddCommGroup H] [NormedSpace ℝ H]
variable [SeminormedAddCommGroup K] [NormedSpace ℝ K]

/-- Recession commutes with precomposition of a member of `Γ₀(K)` by a continuous
linear map whose range meets the effective domain. -/
-- Proof sketch: apply clause (iii) to `g ∘ L`, rewrite `L (x + α • y)` as `L x + α • L y`, and
-- identify the resulting limit with the recession function of `g` evaluated at `L y`.
theorem recessionFunction_comp_continuousLinearMap
    (g : K → Set.Ioi (⊥ : EReal)) (hg : g ∈ Γ₀(K))
    (L : H →L[ℝ] K) (hdom : (Set.range L ∩ effectiveDomain g).Nonempty) :
    (fun y : H ↦
      (recession (g ∘ L)
        (effectiveDomain_comp_nonempty_of_range_inter_nonempty g L hdom) y : EReal)) =
      fun y : H ↦ (recession g hg.2.nonempty (L y) : EReal) := by
  funext y
  have hdom' := hdom
  rcases hdom with ⟨z, hz_range, hz_dom⟩
  rcases hz_range with ⟨x, rfl⟩
  have hcomp_mem : g ∘ L ∈ Γ₀(H) :=
    comp_continuousLinearMap_mem_gammaZero g hg L hdom'
  have hx_comp : x ∈ effectiveDomain (g ∘ L) := by
    simpa [Function.comp, mem_effectiveDomain_iff] using hz_dom
  have hleft :
      Filter.Tendsto
        (fun α : Set.Ioi (0 : ℝ) ↦ ((g ∘ L) (x + (α : ℝ) • y) : EReal) / (α : ℝ))
        Filter.atTop
        (nhds
          ((recession (g ∘ L)
            (effectiveDomain_comp_nonempty_of_range_inter_nonempty g L hdom') y : EReal))) := by
    -- Clause (iii) applied to the composite gives the left-hand limit.
    exact
      tendsto_scaled_ray_values_to_recessionFunction
        (f := g ∘ L) (hf := hcomp_mem) (hx := hx_comp) y
  have hright :
      Filter.Tendsto
        (fun α : Set.Ioi (0 : ℝ) ↦ (g (L x + (α : ℝ) • L y) : EReal) / (α : ℝ))
        Filter.atTop
        (nhds ((recession g hg.2.nonempty (L y) : EReal))) := by
    -- Clause (iii) applied to `g` at the point `L x` gives the right-hand limit.
    exact
      tendsto_scaled_ray_values_to_recessionFunction
        (f := g) (hf := hg) (hx := hz_dom) (y := L y)
  have hleft' :
      Filter.Tendsto
        (fun α : Set.Ioi (0 : ℝ) ↦ (g (L x + (α : ℝ) • L y) : EReal) / (α : ℝ))
        Filter.atTop
        (nhds
          ((recession (g ∘ L)
            (effectiveDomain_comp_nonempty_of_range_inter_nonempty g L hdom') y : EReal))) := by
    -- The scaled-ray functions coincide pointwise after rewriting through linearity of `L`.
    simpa [Function.comp, map_add, map_smul] using hleft
  exact tendsto_nhds_unique hleft' hright

end ContinuousLinear

section InnerProductSpace

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- For a positively homogeneous function `f`, the scaled ray from zero in direction `y`
is constant with value `f y` on the positive real steps. -/
lemma scaledRayAtZero_eq_const_of_positivelyHomogeneous
    (f : H → Set.Ioi (⊥ : EReal))
    (hph : ∀ ⦃a : ℝ⦄, 0 < a → ∀ x : H,
      (f (a • x) : EReal) = (a : EReal) * (f x : EReal))
    (y : H) :
    (fun α : Set.Ioi (0 : ℝ) ↦ (f (0 + (α : ℝ) • y) : EReal) / (α : ℝ)) =
      fun _ ↦ (f y : EReal) := by
  funext α
  -- Rewrite the numerator with positive homogeneity and cancel the positive scalar.
  rw [zero_add, hph α.2 y]
  have hαE : (0 : EReal) < (α : EReal) := by
    exact_mod_cast α.2
  exact
    (EReal.div_eq_iff (ne_bot_of_gt hαE) (EReal.coe_ne_top (α : ℝ)) (ne_of_gt hαE)).2
      (by simp [mul_comm])

/-- For a positively homogeneous member `f` of `Γ₀(H)` with value zero at the origin,
the extended-real recession value in every direction `y` equals `f y`. -/
lemma recession_apply_eq_of_positivelyHomogeneous
    (f : H → Set.Ioi (⊥ : EReal)) (hf : f ∈ Γ₀(H))
    (hzero : (f 0 : EReal) = 0)
    (hph : ∀ ⦃a : ℝ⦄, 0 < a → ∀ x : H,
      (f (a • x) : EReal) = (a : EReal) * (f x : EReal))
    (y : H) :
    (recession f hf.2.nonempty y : EReal) = (f y : EReal) := by
  have h0dom : 0 ∈ effectiveDomain f :=
    zero_mem_effectiveDomain_of_zero_value f hzero
  have hleft :
      Filter.Tendsto
        (fun α : Set.Ioi (0 : ℝ) ↦ (f (0 + (α : ℝ) • y) : EReal) / (α : ℝ))
        Filter.atTop
        (nhds ((recession f hf.2.nonempty y : EReal))) := by
    -- The scaled ray limit from zero gives the recession value.
    exact tendsto_scaled_ray_values_to_recessionFunction (f := f) (hf := hf) (hx := h0dom) y
  have hright :
      Filter.Tendsto
        (fun _ : Set.Ioi (0 : ℝ) ↦ (f y : EReal))
        Filter.atTop
        (nhds (f y : EReal)) := by
    -- The rewritten scaled ray is constant, so its limit is the constant value.
    exact tendsto_const_nhds
  have hleft' :
      Filter.Tendsto
        (fun _ : Set.Ioi (0 : ℝ) ↦ (f y : EReal))
        Filter.atTop
        (nhds ((recession f hf.2.nonempty y : EReal))) := by
    -- Positive homogeneity makes the scaled ray constant.
    rw [← scaledRayAtZero_eq_const_of_positivelyHomogeneous (f := f) hph y]
    exact hleft
  -- The common ray has both limits, so uniqueness identifies the recession value with `f y`.
  exact tendsto_nhds_unique hleft' hright

/-- A positively homogeneous member of `Γ₀(H)` with value zero at the origin equals
its recession function. -/
theorem recession_eq_self_of_positivelyHomogeneous
    (f : H → Set.Ioi (⊥ : EReal)) (hf : f ∈ Γ₀(H))
    (hzero : (f 0 : EReal) = 0)
    (hph : ∀ ⦃a : ℝ⦄, 0 < a → ∀ x : H, (f (a • x) : EReal) = (a : EReal) * (f x : EReal)) :
    recession f hf.2.nonempty = f := by
  funext y
  -- Equality of the extended-real values implies equality of the subtype values.
  apply Subtype.ext
  exact recession_apply_eq_of_positivelyHomogeneous f hf hzero hph y

end InnerProductSpace

end ERealFunction
