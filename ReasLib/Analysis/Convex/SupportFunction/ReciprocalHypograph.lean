/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Siyuan Shao, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.SupportFunction.Coordinate
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Support function of the negative reciprocal hypograph

For the planar region given by `x₀ < 0` and `x₁ ≤ 1 / x₀`, the support value
in direction `y` is `-2 √(y₀ y₁)` when both coordinates of `y` are nonnegative
and is positive infinity if either coordinate is negative. The finite bound is
attained in strictly positive directions and vanishes on the nonnegative axes.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 13.
-/

public section

namespace SupportFunction

/-- The support of the negative reciprocal hypograph is `⊤` in any direction
with a negative coordinate. -/
private lemma reciprocalHypograph_eq_top_of_neg_coord (xStar : Fin 2 → Real)
    (hneg : xStar 0 < 0 ∨ xStar 1 < 0) :
    coordinate {x : Fin 2 → ℝ | x 0 < 0 ∧ x 1 ≤ (x 0)⁻¹} xStar = ⊤ := by
  classical
  set C₃ : Set (Fin 2 → Real) := {x | x 0 < 0 ∧ x 1 ≤ (x 0)⁻¹}
  rw [coordinate_apply]
  refine (sSup_eq_top.2 ?_)
  intro b hbtop
  cases b using EReal.rec with
  | top =>
      exfalso
      simp at hbtop
  | bot =>
      let x : Fin 2 → Real := fun i => if i = 0 then (-1 : Real) else (-1 : Real)
      have hxC₃ : x ∈ C₃ := by
        dsimp [C₃, x]
        constructor <;> simp
      refine ⟨((dotProduct x xStar : Real) : EReal), ⟨x, hxC₃, rfl⟩, ?_⟩
      exact EReal.bot_lt_coe (dotProduct x xStar)
  | coe r =>
      rcases hneg with h0neg | h1neg
      · -- Make `x₀` large negative.
        let c₀ : Real := -xStar 0
        have hc₀ : 0 < c₀ := by
          dsimp [c₀]
          linarith
        let t : Real := max 1 ((r + |xStar 1|) / c₀ + 1)
        have ht1 : (1 : Real) ≤ t := le_max_left _ _
        have htpos : 0 < t := lt_of_lt_of_le (by norm_num) ht1
        let x : Fin 2 → Real := fun i => if i = 0 then -t else (-t)⁻¹
        have hxC₃ : x ∈ C₃ := by
          dsimp [C₃, x]
          constructor
          · simpa using (neg_neg_of_pos htpos)
          · simp
        have hdot :
            dotProduct x xStar = t * c₀ + (-xStar 1) / t := by
          simp [dotProduct, x, Fin.sum_univ_two, c₀, div_eq_mul_inv, mul_comm]
        have hrt : r + |xStar 1| < t * c₀ := by
          have hle : (r + |xStar 1|) / c₀ + 1 ≤ t := le_max_right _ _
          have hle' : ((r + |xStar 1|) / c₀ + 1) * c₀ ≤ t * c₀ :=
            mul_le_mul_of_nonneg_right hle (le_of_lt hc₀)
          have hc₀0 : c₀ ≠ 0 := ne_of_gt hc₀
          have hmul :
              ((r + |xStar 1|) / c₀ + 1) * c₀ = (r + |xStar 1|) + c₀ := by
            calc
                  ((r + |xStar 1|) / c₀ + 1) * c₀ =
                      ((r + |xStar 1|) / c₀) * c₀ + 1 * c₀ := by
                    simp [add_mul]
              _ = (r + |xStar 1|) + c₀ := by
                    have hdiv : ((r + |xStar 1|) / c₀) * c₀ = (r + |xStar 1|) := by
                      calc
                        ((r + |xStar 1|) / c₀) * c₀ = ((r + |xStar 1|) * c₀) / c₀ := by
                          simp [div_mul_eq_mul_div]
                        _ = (r + |xStar 1|) := by
                          simp [hc₀0]
                    simp [hdiv]
          have hlt : r + |xStar 1| < ((r + |xStar 1|) / c₀ + 1) * c₀ := by
            calc
              r + |xStar 1| < (r + |xStar 1|) + c₀ :=
                lt_add_of_pos_right (r + |xStar 1|) hc₀
              _ = ((r + |xStar 1|) / c₀ + 1) * c₀ := by symm; exact hmul
          exact lt_of_lt_of_le hlt hle'
        have habs : -|xStar 1| ≤ (-xStar 1) / t := by
          have ht0 : 0 < t := htpos
          have habsdiv : |xStar 1| / t ≤ |xStar 1| :=
            div_le_self (abs_nonneg (xStar 1)) ht1
          have habsdiv' : -|xStar 1| ≤ (-|xStar 1|) / t := by
            simpa [neg_div] using (neg_le_neg habsdiv)
          have habs_le : (-|xStar 1|) / t ≤ (-xStar 1) / t := by
            have : -|xStar 1| ≤ -xStar 1 := by
              simpa using (neg_le_neg (le_abs_self (xStar 1)))
            exact div_le_div_of_nonneg_right this (le_of_lt ht0)
          exact le_trans habsdiv' habs_le
        have hrlt : r < dotProduct x xStar := by
          have hlower : t * c₀ - |xStar 1| ≤ dotProduct x xStar := by
            have : t * c₀ - |xStar 1| ≤ t * c₀ + (-xStar 1) / t := by
              linarith [habs]
            simpa [hdot, sub_eq_add_neg] using this
          have : r < t * c₀ - |xStar 1| := by linarith [hrt]
          exact lt_of_lt_of_le this hlower
        refine ⟨((dotProduct x xStar : Real) : EReal), ⟨x, hxC₃, rfl⟩, ?_⟩
        exact (EReal.coe_lt_coe_iff.2 hrlt)
      · -- Make `x₁` large negative.
        let c₁ : Real := -xStar 1
        have hc₁ : 0 < c₁ := by
          dsimp [c₁]
          linarith
        let t : Real := max 1 ((r + xStar 0) / c₁ + 1)
        have ht1 : (1 : Real) ≤ t := le_max_left _ _
        let x : Fin 2 → Real := fun i => if i = 0 then (-1 : Real) else -t
        have hxC₃ : x ∈ C₃ := by
          dsimp [C₃, x]
          constructor
          · simp
          · have : -t ≤ (-1 : Real) := neg_le_neg ht1
            simpa using this
        have hdot : dotProduct x xStar = -xStar 0 + t * c₁ := by
          simp [dotProduct, x, Fin.sum_univ_two, c₁, mul_comm]
        have hrt : r + xStar 0 < t * c₁ := by
          have hle : (r + xStar 0) / c₁ + 1 ≤ t := le_max_right _ _
          have hle' : ((r + xStar 0) / c₁ + 1) * c₁ ≤ t * c₁ :=
            mul_le_mul_of_nonneg_right hle (le_of_lt hc₁)
          have hc₁0 : c₁ ≠ 0 := ne_of_gt hc₁
          have hmul : ((r + xStar 0) / c₁ + 1) * c₁ = (r + xStar 0) + c₁ := by
            calc
              ((r + xStar 0) / c₁ + 1) * c₁ = ((r + xStar 0) / c₁) * c₁ + 1 * c₁ := by
                simp [add_mul]
              _ = (r + xStar 0) + c₁ := by
                have hdiv : ((r + xStar 0) / c₁) * c₁ = (r + xStar 0) := by
                  calc
                    ((r + xStar 0) / c₁) * c₁ = ((r + xStar 0) * c₁) / c₁ := by
                      simp [div_mul_eq_mul_div]
                    _ = (r + xStar 0) := by
                      simp [hc₁0]
                simp [hdiv]
          have hlt : r + xStar 0 < ((r + xStar 0) / c₁ + 1) * c₁ := by
            calc
              r + xStar 0 < (r + xStar 0) + c₁ :=
                lt_add_of_pos_right (r + xStar 0) hc₁
              _ = ((r + xStar 0) / c₁ + 1) * c₁ := by symm; exact hmul
          exact lt_of_lt_of_le hlt hle'
        have hrlt : r < dotProduct x xStar := by
          have : r < -xStar 0 + t * c₁ := by linarith [hrt]
          simpa [hdot] using this
        refine ⟨((dotProduct x xStar : Real) : EReal), ⟨x, hxC₃, rfl⟩, ?_⟩
        exact (EReal.coe_lt_coe_iff.2 hrlt)

/-- For a point `x` of the negative reciprocal hypograph and `xStar ≥ 0`, the dot product is bounded above by
`-2 * sqrt (xStar 0 * xStar 1)`. -/
private lemma dotProduct_le_reciprocalHypograph_bound (x xStar : Fin 2 → Real)
    (hx0 : x 0 < 0) (hx1 : x 1 ≤ (x 0)⁻¹) (hxStar0 : 0 ≤ xStar 0) (hxStar1 : 0 ≤ xStar 1) :
    dotProduct x xStar ≤ -2 * Real.sqrt (xStar 0 * xStar 1) := by
  set t : Real := -x 0
  have ht : 0 < t := by
    dsimp [t]
    linarith
  have hx0' : x 0 = -t := by simp [t]
  have hx1' : x 1 ≤ -t⁻¹ := by
    simpa [hx0', inv_neg] using hx1
  have hdot : dotProduct x xStar = x 0 * xStar 0 + x 1 * xStar 1 := by
    simp [dotProduct, Fin.sum_univ_two]
  have hAMGM : 2 * Real.sqrt (xStar 0 * xStar 1) ≤ xStar 0 * t + xStar 1 / t := by
    have ha : 0 ≤ xStar 0 * t := mul_nonneg hxStar0 (le_of_lt ht)
    have hb : 0 ≤ xStar 1 / t := by
      have : 0 ≤ t⁻¹ := le_of_lt (inv_pos.2 ht)
      simpa [div_eq_mul_inv, mul_comm] using mul_nonneg hxStar1 this
    have ht0 : t ≠ 0 := ht.ne'
    have hsq :
        (Real.sqrt (xStar 0 * xStar 1)) ^ 2 = (xStar 0 * t) * (xStar 1 / t) := by
      have hnonneg : 0 ≤ xStar 0 * xStar 1 := mul_nonneg hxStar0 hxStar1
      have hsqrt : (Real.sqrt (xStar 0 * xStar 1)) ^ 2 = xStar 0 * xStar 1 := by
        simpa using Real.sq_sqrt hnonneg
      -- Cancel `t` in the product.
      have hprod : (xStar 0 * t) * (xStar 1 / t) = xStar 0 * xStar 1 := by
        simp [div_eq_mul_inv, mul_assoc, mul_comm, ht0]
      simp [hsqrt, hprod]
    simpa [pow_two, two_mul] using (two_mul_le_add_of_sq_le_mul ha hb hsq.le)
  have hfinal : -(xStar 0 * t + xStar 1 / t) ≤ -2 * Real.sqrt (xStar 0 * xStar 1) := by
    have h := neg_le_neg hAMGM
    -- `h : -(xStar 0 * t + xStar 1 / t) ≤ -(2 * sqrt(..))`
    simpa [neg_mul, mul_assoc, mul_comm] using h
  have hx1mul : x 1 * xStar 1 ≤ (-t⁻¹) * xStar 1 :=
    mul_le_mul_of_nonneg_right hx1' hxStar1
  have hdot_le :
      x 0 * xStar 0 + x 1 * xStar 1 ≤ x 0 * xStar 0 + (-t⁻¹) * xStar 1 :=
    add_le_add_right hx1mul (x 0 * xStar 0)
  have hneg : x 0 * xStar 0 + (-t⁻¹) * xStar 1 = -(xStar 0 * t + xStar 1 / t) := by
    simp [hx0', div_eq_mul_inv, add_comm, mul_comm]
  calc
    dotProduct x xStar = x 0 * xStar 0 + x 1 * xStar 1 := hdot
    _ ≤ x 0 * xStar 0 + (-t⁻¹) * xStar 1 := hdot_le
    _ = -(xStar 0 * t + xStar 1 / t) := hneg
    _ ≤ -2 * Real.sqrt (xStar 0 * xStar 1) := hfinal

/-- The support of the negative reciprocal hypograph vanishes on the nonnegative
coordinate axes. -/
private lemma reciprocalHypograph_eq_zero_of_mul_eq_zero (xStar : Fin 2 → Real)
    (hxStar0 : 0 ≤ xStar 0) (hxStar1 : 0 ≤ xStar 1) (hprod : xStar 0 * xStar 1 = 0) :
    coordinate {x : Fin 2 → ℝ | x 0 < 0 ∧ x 1 ≤ (x 0)⁻¹} xStar = (0 : EReal) := by
  classical
  set C₃ : Set (Fin 2 → Real) := {x | x 0 < 0 ∧ x 1 ≤ (x 0)⁻¹}
  have hsup_le : coordinate C₃ xStar ≤ (0 : EReal) := by
    rw [coordinate_apply]
    refine sSup_le ?_
    intro z hz
    rcases hz with ⟨x, hxC₃, rfl⟩
    rcases hxC₃ with ⟨hx0, hx1⟩
    have hle :
        dotProduct x xStar ≤ -2 * Real.sqrt (xStar 0 * xStar 1) :=
      dotProduct_le_reciprocalHypograph_bound (x := x) (xStar := xStar) hx0 hx1 hxStar0 hxStar1
    have hle' : dotProduct x xStar ≤ 0 := by
      simpa [hprod] using hle
    exact (EReal.coe_le_coe_iff.2 hle')
  have h0le : (0 : EReal) ≤ coordinate C₃ xStar := by
    rw [coordinate_apply]
    refine le_of_forall_lt ?_
    intro c hc
    cases c using EReal.rec with
    | top =>
        exfalso
        simp at hc
    | bot =>
        let x : Fin 2 → Real := fun i => if i = 0 then (-1 : Real) else (-1 : Real)
        have hxC₃ : x ∈ C₃ := by
          dsimp [C₃, x]
          constructor <;> simp
        refine (lt_sSup_iff.2 ?_)
        refine ⟨((dotProduct x xStar : Real) : EReal), ⟨x, hxC₃, rfl⟩, ?_⟩
        exact EReal.bot_lt_coe (dotProduct x xStar)
    | coe r =>
        have hr : r < 0 := by
          simpa using (EReal.coe_lt_coe_iff.1 hc)
        have hr2 : r < r / 2 := by linarith
        have hzero : xStar 0 = 0 ∨ xStar 1 = 0 := by
          exact mul_eq_zero.mp hprod
        rcases hzero with hx0 | hx1
        · by_cases hx1' : xStar 1 = 0
          · -- `xStar = 0`: any point gives dot product `0`.
            let x : Fin 2 → Real := fun i => if i = 0 then (-1 : Real) else (-1 : Real)
            have hxC₃ : x ∈ C₃ := by
              dsimp [C₃, x]
              constructor <;> simp
            refine (lt_sSup_iff.2 ?_)
            refine ⟨((dotProduct x xStar : Real) : EReal), ⟨x, hxC₃, rfl⟩, ?_⟩
            have : dotProduct x xStar = 0 := by
              simp [dotProduct, x, Fin.sum_univ_two, hx0, hx1']
            simpa [this] using (show (r : EReal) < (0 : EReal) from (EReal.coe_lt_coe_iff.2 hr))
          · -- Vary `x₁` to make the dot product any negative real.
            have hxStar1pos : 0 < xStar 1 := lt_of_le_of_ne hxStar1 (Ne.symm hx1')
            let y : Real := (r / 2) / xStar 1
            have hyneg : y < 0 := div_neg_of_neg_of_pos (by linarith [hr]) hxStar1pos
            let x : Fin 2 → Real := fun i => if i = 0 then y⁻¹ else y
            have hxC₃ : x ∈ C₃ := by
              dsimp [C₃, x]
              constructor
              · simpa using (inv_lt_zero.2 hyneg)
              · simp
            have hdot : dotProduct x xStar = r / 2 := by
              have hx' : dotProduct x xStar = y * xStar 1 := by
                simp [dotProduct, x, Fin.sum_univ_two, hx0]
              have hxStar1ne : xStar 1 ≠ 0 := hx1'
              have hy : y * xStar 1 = r / 2 := by
                calc
                  y * xStar 1 = ((r / 2) / xStar 1) * xStar 1 := by rfl
                  _ = (r / 2) * xStar 1 / xStar 1 := by
                    simpa using (div_mul_eq_mul_div (r / 2) (xStar 1) (xStar 1))
                  _ = r / 2 := by
                    simpa using (mul_div_cancel_right₀ (r / 2) hxStar1ne)
              exact hx'.trans hy
            refine (lt_sSup_iff.2 ?_)
            refine ⟨((dotProduct x xStar : Real) : EReal), ⟨x, hxC₃, rfl⟩, ?_⟩
            have hrlt : r < dotProduct x xStar := by
              simpa [hdot] using hr2
            exact (EReal.coe_lt_coe_iff.2 hrlt)
        · by_cases hx0' : xStar 0 = 0
          · -- `xStar = 0`: any point gives dot product `0`.
            let x : Fin 2 → Real := fun i => if i = 0 then (-1 : Real) else (-1 : Real)
            have hxC₃ : x ∈ C₃ := by
              dsimp [C₃, x]
              constructor <;> simp
            refine (lt_sSup_iff.2 ?_)
            refine ⟨((dotProduct x xStar : Real) : EReal), ⟨x, hxC₃, rfl⟩, ?_⟩
            have : dotProduct x xStar = 0 := by
              simp [dotProduct, x, Fin.sum_univ_two, hx0', hx1]
            simpa [this] using (show (r : EReal) < (0 : EReal) from (EReal.coe_lt_coe_iff.2 hr))
          · -- Vary `x₀` to make the dot product any negative real.
            have hxStar0pos : 0 < xStar 0 := lt_of_le_of_ne hxStar0 (Ne.symm hx0')
            let x0 : Real := (r / 2) / xStar 0
            have hx0neg : x0 < 0 := div_neg_of_neg_of_pos (by linarith [hr]) hxStar0pos
            let x : Fin 2 → Real := fun i => if i = 0 then x0 else x0⁻¹
            have hxC₃ : x ∈ C₃ := by
              dsimp [C₃, x]
              constructor
              · simpa [x0] using hx0neg
              · simp
            have hdot : dotProduct x xStar = r / 2 := by
              have hx' : dotProduct x xStar = x0 * xStar 0 := by
                simp [dotProduct, x, Fin.sum_univ_two, hx1]
              have hxStar0ne : xStar 0 ≠ 0 := hx0'
              have hx0mul : x0 * xStar 0 = r / 2 := by
                calc
                  x0 * xStar 0 = ((r / 2) / xStar 0) * xStar 0 := by rfl
                  _ = (r / 2) * xStar 0 / xStar 0 := by
                    simpa using (div_mul_eq_mul_div (r / 2) (xStar 0) (xStar 0))
                  _ = r / 2 := by
                    simpa using (mul_div_cancel_right₀ (r / 2) hxStar0ne)
              exact hx'.trans hx0mul
            refine (lt_sSup_iff.2 ?_)
            refine ⟨((dotProduct x xStar : Real) : EReal), ⟨x, hxC₃, rfl⟩, ?_⟩
            have hrlt : r < dotProduct x xStar := by
              simpa [hdot] using hr2
            exact (EReal.coe_lt_coe_iff.2 hrlt)
  exact le_antisymm hsup_le h0le

/-- In a strictly positive direction `xStar`, the dot product attains
`-2 * sqrt (xStar 0 * xStar 1)` on the negative reciprocal hypograph. -/
private lemma exists_dotProduct_eq_reciprocalHypograph_bound (xStar : Fin 2 → Real)
    (hxStar0 : 0 < xStar 0) (hxStar1 : 0 < xStar 1) :
    ∃ x : Fin 2 → Real,
      x 0 < 0 ∧ x 1 ≤ (x 0)⁻¹ ∧ dotProduct x xStar = -2 * Real.sqrt (xStar 0 * xStar 1) := by
  let sa : Real := Real.sqrt (xStar 0)
  let sb : Real := Real.sqrt (xStar 1)
  have hsa_pos : 0 < sa := Real.sqrt_pos.2 hxStar0
  have hsb_pos : 0 < sb := Real.sqrt_pos.2 hxStar1
  have hsa0 : sa ≠ 0 := (Real.sqrt_ne_zero (le_of_lt hxStar0)).2 (ne_of_gt hxStar0)
  have hsb0 : sb ≠ 0 := (Real.sqrt_ne_zero (le_of_lt hxStar1)).2 (ne_of_gt hxStar1)
  let t : Real := sb / sa
  have htpos : 0 < t := div_pos hsb_pos hsa_pos
  let x : Fin 2 → Real := fun i => if i = 0 then -t else (-t)⁻¹
  have hx0 : x 0 < 0 := by
    simp [x, htpos]
  have hx1 : x 1 ≤ (x 0)⁻¹ := by
    simp [x]
  refine ⟨x, hx0, hx1, ?_⟩
  have hxStar0' : xStar 0 = sa * sa := by
    simpa [sa, mul_comm, mul_left_comm, mul_assoc] using (Real.mul_self_sqrt (le_of_lt hxStar0)).symm
  have hxStar1' : xStar 1 = sb * sb := by
    simpa [sb, mul_comm, mul_left_comm, mul_assoc] using (Real.mul_self_sqrt (le_of_lt hxStar1)).symm
  have hmul0 : xStar 0 * t = sa * sb := by
    calc
      xStar 0 * t = xStar 0 * (sb / sa) := by rfl
      _ = xStar 0 * sb / sa := by simp [mul_div_assoc]
      _ = (sa * sa) * sb / sa := by simp [hxStar0']
      _ = sa * (sa * sb) / sa := by simp [mul_assoc]
      _ = sa * sb := by
        simpa [mul_assoc] using (mul_div_cancel_left₀ (sa * sb) hsa0)
  have hdiv1 : xStar 1 / t = sa * sb := by
    calc
      xStar 1 / t = xStar 1 / (sb / sa) := by rfl
      _ = xStar 1 * sa / sb := by
        simpa using (div_div_eq_mul_div (xStar 1) sb sa)
      _ = (sb * sb) * sa / sb := by simp [hxStar1']
      _ = sb * (sb * sa) / sb := by simp [mul_assoc]
      _ = sb * sa := by
        simpa [mul_assoc] using (mul_div_cancel_left₀ (sb * sa) hsb0)
      _ = sa * sb := by ring
  have hsqrt : Real.sqrt (xStar 0 * xStar 1) = sa * sb := by
    have hx0nonneg : 0 ≤ xStar 0 := le_of_lt hxStar0
    simpa [sa, sb] using (Real.sqrt_mul hx0nonneg (xStar 1))
  calc
    dotProduct x xStar = (-t) * xStar 0 + (-t)⁻¹ * xStar 1 := by
      simp [dotProduct, x, Fin.sum_univ_two]
    _ = -(xStar 0 * t + xStar 1 / t) := by
      simp [inv_neg, div_eq_mul_inv, add_comm, mul_comm]
    _ = -(sa * sb + sa * sb) := by simp [hmul0, hdiv1]
    _ = -2 * (sa * sb) := by ring
    _ = -2 * Real.sqrt (xStar 0 * xStar 1) := by simp [hsqrt]

/-- The support of the negative reciprocal hypograph is `-2 * √(y₀ * y₁)` in
a direction with both coordinates nonnegative, and `⊤` otherwise. -/
theorem coordinate_reciprocalHypograph (xStar : Fin 2 → Real) :
    coordinate {x : Fin 2 → ℝ | x 0 < 0 ∧ x 1 ≤ (x 0)⁻¹} xStar =
      if (0 ≤ xStar 0 ∧ 0 ≤ xStar 1) then
        ((-2 * Real.sqrt (xStar 0 * xStar 1) : Real) : EReal)
      else
        ⊤ := by
  classical
  by_cases hnonneg : (0 ≤ xStar 0 ∧ 0 ≤ xStar 1)
  · have hx0 : 0 ≤ xStar 0 := hnonneg.1
    have hx1 : 0 ≤ xStar 1 := hnonneg.2
    set C₃ : Set (Fin 2 → Real) := {x | x 0 < 0 ∧ x 1 ≤ (x 0)⁻¹}
    have hsup_le :
        coordinate C₃ xStar ≤
          ((-2 * Real.sqrt (xStar 0 * xStar 1) : Real) : EReal) := by
      rw [coordinate_apply]
      refine sSup_le ?_
      intro z hz
      rcases hz with ⟨x, hxC₃, rfl⟩
      rcases hxC₃ with ⟨hx0', hx1'⟩
      have hle :
          dotProduct x xStar ≤ -2 * Real.sqrt (xStar 0 * xStar 1) :=
        dotProduct_le_reciprocalHypograph_bound (x := x) (xStar := xStar) hx0' hx1' hx0 hx1
      exact (EReal.coe_le_coe_iff.2 hle)
    have hle_sup :
        ((-2 * Real.sqrt (xStar 0 * xStar 1) : Real) : EReal) ≤
          coordinate C₃ xStar := by
      by_cases hpos : (0 < xStar 0 ∧ 0 < xStar 1)
      · rcases
          exists_dotProduct_eq_reciprocalHypograph_bound (xStar := xStar) hpos.1 hpos.2 with
          ⟨x, hx0', hx1', hdot⟩
        rw [coordinate_apply]
        have hxmem :
            ((dotProduct x xStar : Real) : EReal) ∈
              ((fun x => ((dotProduct x xStar : ℝ) : EReal)) '' C₃) :=
          ⟨x, ⟨hx0', hx1'⟩, rfl⟩
        have hle : ((dotProduct x xStar : Real) : EReal) ≤
            sSup ((fun x => ((dotProduct x xStar : ℝ) : EReal)) '' C₃) :=
          le_sSup hxmem
        simpa [hdot] using hle
      · have hzero : xStar 0 * xStar 1 = 0 := by
          have : ¬ 0 < xStar 0 ∨ ¬ 0 < xStar 1 := not_and_or.1 hpos
          rcases this with h0 | h1'
          · have hx0eq : xStar 0 = 0 := le_antisymm (le_of_not_gt h0) hx0
            simp [hx0eq]
          · have hx1eq : xStar 1 = 0 := le_antisymm (le_of_not_gt h1') hx1
            simp [hx1eq]
        have hsupp0 :
            coordinate C₃ xStar = (0 : EReal) :=
          reciprocalHypograph_eq_zero_of_mul_eq_zero (xStar := xStar) hx0 hx1
            hzero
        -- Reduce to `0 ≤ 0` after rewriting both sides.
        rw [hsupp0]
        simp [hzero]
    simpa [hnonneg, C₃] using (le_antisymm hsup_le hle_sup)
  · have hneg : xStar 0 < 0 ∨ xStar 1 < 0 := by
      have : ¬ 0 ≤ xStar 0 ∨ ¬ 0 ≤ xStar 1 := not_and_or.1 hnonneg
      rcases this with h0 | h1
      · exact Or.inl (lt_of_not_ge h0)
      · exact Or.inr (lt_of_not_ge h1)
    simpa [hnonneg] using (reciprocalHypograph_eq_top_of_neg_coord (xStar := xStar) hneg)

end SupportFunction
