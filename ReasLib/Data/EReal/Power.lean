/-
Project repository: https://github.com/optpku/ReasLib
-/

module

/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yijie Wang, Yunxi Duan, Zaiwen Wen
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Operations
import ReasLib.Data.EReal.PositiveScaling

/-!
# Powers of extended real numbers

The profile `phiPow r` takes the real power of the positive part at a
finite input, sends `⊥` to zero, and fixes `⊤`. It is monotone for
nonnegative exponents. On nonnegative inputs, scaling by a positive
real `t` scales the output by `t ^ r`.

For a positive exponent, its reciprocal gives an inverse on nonnegative
extended reals. Consequently the sublevel at `1 / p` of a nonnegative
function becomes the unit sublevel after scaling by `p` and applying
the reciprocal power.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 15,
  for the applications to positively homogeneous functions.
-/

public section

/-- The extended-real power profile of exponent `r` sends `⊥` to zero and `⊤` to `⊤`.
At a finite input `z` it raises `max z.toReal 0` to the real power `r`. -/
@[expose] noncomputable def phiPow (r : ℝ) : EReal → EReal := fun z =>
  if z = ⊥ then (0 : EReal) else if z = ⊤ then (⊤ : EReal) else (Real.rpow (max z.toReal 0) r : EReal)

/-- Scaling a nonnegative extended-real input by a positive real `t` scales the power
profile of real exponent `r` by `Real.rpow t r`. -/
lemma phiPow_mul_of_nonneg {r : ℝ} {z : EReal} {t : ℝ} (hz : 0 ≤ z) (ht : 0 < t) :
    phiPow r (((t : ℝ) : EReal) * z) =
      ((Real.rpow t r : ℝ) : EReal) * phiPow r z := by
  classical
  by_cases hz_top : z = ⊤
  ·
    have hmul_top : ((t : ℝ) : EReal) * (⊤ : EReal) = (⊤ : EReal) :=
      EReal.coe_mul_top_of_pos ht
    have hmul_top' : ((Real.rpow t r : ℝ) : EReal) * (⊤ : EReal) = (⊤ : EReal) :=
      EReal.coe_mul_top_of_pos (Real.rpow_pos_of_pos ht r)
    have hphi_left : phiPow r (((t : ℝ) : EReal) * (⊤ : EReal)) = (⊤ : EReal) := by
      simp [phiPow, hmul_top]
    have hphi_right : ((Real.rpow t r : ℝ) : EReal) * phiPow r (⊤ : EReal) = (⊤ : EReal) := by
      simpa [phiPow] using hmul_top'
    calc
      phiPow r (((t : ℝ) : EReal) * z) = (⊤ : EReal) := by
        simpa [hz_top] using hphi_left
      _ = ((Real.rpow t r : ℝ) : EReal) * phiPow r z := by
        simpa [hz_top] using hphi_right.symm
  ·
    have hz_ne_bot : z ≠ (⊥ : EReal) := by
      intro hbot
      have hz' := hz
      simp [hbot] at hz'
    have hz_coe : (z.toReal : EReal) = z :=
      EReal.coe_toReal (x := z) hz_top hz_ne_bot
    have hz_nonneg : 0 ≤ z.toReal := by
      have : (0 : EReal) ≤ (z.toReal : EReal) := by simpa [hz_coe] using hz
      exact (EReal.coe_le_coe_iff).1 this
    have hmul_coe : ((t : ℝ) : EReal) * z = ((t * z.toReal : ℝ) : EReal) := by
      calc
        ((t : ℝ) : EReal) * z = ((t : ℝ) : EReal) * (z.toReal : EReal) := by
          simp [hz_coe]
        _ = ((t * z.toReal : ℝ) : EReal) := by
          simp [EReal.coe_mul]
    have hmul_top : ((t * z.toReal : ℝ) : EReal) ≠ ⊤ := EReal.coe_ne_top _
    have hmul_bot : ((t * z.toReal : ℝ) : EReal) ≠ ⊥ := EReal.coe_ne_bot _
    have hmul_nonneg : 0 ≤ t * z.toReal := mul_nonneg (le_of_lt ht) hz_nonneg
    have hphi_z : phiPow r z = ((Real.rpow z.toReal r : ℝ) : EReal) := by
      simp [phiPow, hz_top, hz_ne_bot, max_eq_left hz_nonneg]
    have hphi_mul :
        phiPow r (((t : ℝ) : EReal) * z) = ((Real.rpow (t * z.toReal) r : ℝ) : EReal) := by
      have hmul_coe' : ((t : ℝ) : EReal) * z = ((t * z.toReal : ℝ) : EReal) := hmul_coe
      simp [phiPow, hmul_coe', hmul_top, hmul_bot, max_eq_left hmul_nonneg, EReal.toReal_coe,
        -EReal.coe_mul]
    have hmul_rpow :
        Real.rpow (t * z.toReal) r = Real.rpow t r * Real.rpow z.toReal r := by
      simpa using
        (Real.mul_rpow (x := t) (y := z.toReal) (z := r) (hx := le_of_lt ht) (hy := hz_nonneg))
    have hmul_rpow_coe :
        ((Real.rpow (t * z.toReal) r : ℝ) : EReal) =
          ((Real.rpow t r * Real.rpow z.toReal r : ℝ) : EReal) := by
      exact_mod_cast hmul_rpow
    calc
      phiPow r (((t : ℝ) : EReal) * z) = ((Real.rpow (t * z.toReal) r : ℝ) : EReal) := hphi_mul
      _ = ((Real.rpow t r : ℝ) : EReal) * ((Real.rpow z.toReal r : ℝ) : EReal) := by
        calc
          ((Real.rpow (t * z.toReal) r : ℝ) : EReal) =
              ((Real.rpow t r * Real.rpow z.toReal r : ℝ) : EReal) := hmul_rpow_coe
          _ = ((Real.rpow t r : ℝ) : EReal) * ((Real.rpow z.toReal r : ℝ) : EReal) := by
            simp [EReal.coe_mul]
      _ = ((Real.rpow t r : ℝ) : EReal) * phiPow r z := by
        simp [hphi_z]

/-- The power profile is monotone for nonnegative exponents. -/
lemma phiPow_mono {r : ℝ} (hr : 0 ≤ r) : Monotone (phiPow r) := by
  intro a b hab
  by_cases hb_top : b = ⊤
  · simp [phiPow, hb_top]
  by_cases ha_bot : a = ⊥
  ·
    have hnonneg : (0 : EReal) ≤ phiPow r b := by
      by_cases hb_bot : b = ⊥
      · simp [phiPow, hb_bot]
      ·
        have hb_ne_top : b ≠ ⊤ := hb_top
        have hb_ne_bot : b ≠ ⊥ := hb_bot
        have hpow_nonneg : 0 ≤ Real.rpow (max b.toReal 0) r := by
          simpa using (Real.rpow_nonneg (le_max_right _ _) r)
        have hpow_nonneg' :
            (0 : EReal) ≤ ((Real.rpow (max b.toReal 0) r : ℝ) : EReal) := by
          exact_mod_cast hpow_nonneg
        have hphi :
            phiPow r b = ((Real.rpow (max b.toReal 0) r : ℝ) : EReal) := by
          simp [phiPow, hb_ne_top, hb_ne_bot]
        simpa [hphi] using hpow_nonneg'
    simpa [phiPow, ha_bot] using hnonneg
  by_cases ha_top : a = ⊤
  ·
    have : b = ⊤ := by
      have : (⊤ : EReal) ≤ b := by simpa [ha_top] using hab
      exact (top_le_iff.mp this)
    exact (hb_top this).elim
  have hb_bot : b ≠ ⊥ := by
    intro hbot
    have : a = ⊥ := by
      have : a ≤ (⊥ : EReal) := by simpa [hbot] using hab
      exact le_bot_iff.mp this
    exact (ha_bot this).elim
  have ha_ne_top : a ≠ ⊤ := ha_top
  have hb_ne_top : b ≠ ⊤ := hb_top
  have ha_ne_bot : a ≠ ⊥ := ha_bot
  have ha_coe : (a.toReal : EReal) = a :=
    EReal.coe_toReal (x := a) ha_ne_top ha_ne_bot
  have hb_coe : (b.toReal : EReal) = b :=
    EReal.coe_toReal (x := b) hb_ne_top hb_bot
  have hab_real : a.toReal ≤ b.toReal := by
    have : (a.toReal : EReal) ≤ (b.toReal : EReal) := by simpa [ha_coe, hb_coe] using hab
    exact (EReal.coe_le_coe_iff).1 this
  have hmax : max a.toReal 0 ≤ max b.toReal 0 := by
    exact max_le_max hab_real (le_rfl)
  have hpow :
      Real.rpow (max a.toReal 0) r ≤ Real.rpow (max b.toReal 0) r := by
    exact Real.rpow_le_rpow (le_max_right _ _) hmax hr
  have hpow' :
      ((Real.rpow (max a.toReal 0) r : ℝ) : EReal) ≤
        ((Real.rpow (max b.toReal 0) r : ℝ) : EReal) := by
    exact_mod_cast hpow
  have hphi_a :
      phiPow r a = ((Real.rpow (max a.toReal 0) r : ℝ) : EReal) := by
    simp [phiPow, ha_ne_top, ha_ne_bot]
  have hphi_b :
      phiPow r b = ((Real.rpow (max b.toReal 0) r : ℝ) : EReal) := by
    simp [phiPow, hb_ne_top, hb_bot]
  simpa [hphi_a, hphi_b] using hpow'

/-- On nonnegative extended reals, applying the reciprocal of a positive
exponent after that exponent recovers the original input. -/
lemma phiPow_inv_phiPow {p : ℝ} (hp : 0 < p) {z : EReal} (hz : 0 ≤ z) :
    phiPow (1 / p) (phiPow p z) = z := by
  by_cases hz_top : z = ⊤
  · simp [phiPow, hz_top]
  have hz_bot : z ≠ ⊥ := by
    intro h
    exact (not_le_of_gt (EReal.bot_lt_coe (0 : ℝ))) (h ▸ hz)
  have hz_coe : (z.toReal : EReal) = z := EReal.coe_toReal hz_top hz_bot
  have hz_real : 0 ≤ z.toReal :=
    EReal.coe_le_coe_iff.mp (by simpa only [hz_coe, EReal.coe_zero] using hz)
  have hinner : phiPow p z = ((z.toReal ^ p : ℝ) : EReal) := by
    simp [phiPow, hz_top, hz_bot, max_eq_left hz_real, Real.rpow_eq_pow]
  have hnonneg : 0 ≤ z.toReal ^ p := Real.rpow_nonneg hz_real _
  have hpow : (z.toReal ^ p) ^ (1 / p) = z.toReal := by
    simpa only [one_div] using Real.rpow_rpow_inv hz_real (ne_of_gt hp)
  rw [hinner]
  calc
    phiPow (1 / p) ((z.toReal ^ p : ℝ) : EReal) =
        (((z.toReal ^ p) ^ (1 / p) : ℝ) : EReal) := by
      simp [phiPow, max_eq_left hnonneg, Real.rpow_eq_pow]
    _ = z := by rw [hpow, hz_coe]

/-- On nonnegative extended reals, a positive exponent inverts its reciprocal
exponent in the power profile. -/
lemma phiPow_phiPow_inv {p : ℝ} (hp : 0 < p) {z : EReal} (hz : 0 ≤ z) :
    phiPow p (phiPow (1 / p) z) = z := by
  simpa only [one_div, inv_inv] using phiPow_inv_phiPow (one_div_pos.mpr hp) hz

/-- For a pointwise nonnegative extended-real function on a real coordinate space
and a positive real `p`, the sublevel at `1 / p` is the unit sublevel of the
function obtained by scaling by `p` and taking the reciprocal power. -/
lemma sublevel_one_div_eq_phiPow_unitSublevel {n : ℕ} {p : ℝ} {f : (Fin n → ℝ) → EReal}
    (hp : 0 < p) (hnonneg : ∀ x, (0 : EReal) ≤ f x) :
    {x | f x ≤ ((1 / p : ℝ) : EReal)} =
      {x | phiPow (1 / p) ((p : EReal) * f x) ≤ (1 : EReal)} := by
  let scale := EReal.mulPosOrderIso p hp
  have hscale : scale ((1 / p : ℝ) : EReal) = 1 := by
    change (p : EReal) * ((1 / p : ℝ) : EReal) = 1
    rw [one_div, ← EReal.coe_mul, mul_inv_cancel₀ (ne_of_gt hp), EReal.coe_one]
  have hpow_one (r : ℝ) : phiPow r (1 : EReal) = 1 := by
    have hbot : (1 : EReal) ≠ ⊥ := EReal.coe_ne_bot (1 : ℝ)
    have htop : (1 : EReal) ≠ ⊤ := EReal.coe_ne_top (1 : ℝ)
    simp [phiPow, hbot, htop, EReal.toReal_one, Real.rpow_eq_pow]
  ext x
  change f x ≤ ((1 / p : ℝ) : EReal) ↔ phiPow (1 / p) ((p : EReal) * f x) ≤ 1
  calc
    f x ≤ ((1 / p : ℝ) : EReal) ↔ scale (f x) ≤ scale ((1 / p : ℝ) : EReal) :=
      scale.le_iff_le.symm
    _ ↔ (p : EReal) * f x ≤ 1 := by rw [hscale, EReal.mulPosOrderIso_apply]
    _ ↔ phiPow (1 / p) ((p : EReal) * f x) ≤ 1 := by
      constructor
      · intro hx
        simpa only [hpow_one] using phiPow_mono (one_div_pos.mpr hp).le hx
      · intro hx
        have hp_nonneg : (0 : EReal) ≤ (p : EReal) := by exact_mod_cast hp.le
        have hscaled := EReal.mul_nonneg hp_nonneg (hnonneg x)
        simpa only [hpow_one, phiPow_phiPow_inv hp hscaled] using phiPow_mono hp.le hx
