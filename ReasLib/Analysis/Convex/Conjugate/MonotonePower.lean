/-
Project repository: https://github.com/optpku/ReasLib
-/

module

/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yijie Wang, Yunxi Duan, Zaiwen Wen
-/

public import ReasLib.Analysis.Convex.Conjugate.MonotoneRay
public import ReasLib.Data.EReal.Power
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Monotone conjugates of normalized powers

For conjugate exponents `p > 1` and `q`, the monotone conjugate of
`t ↦ t ^ p / p` on the nonnegative ray is `s ↦ s ^ q / q`. The formula
includes zero and positive infinity. The module also verifies monotonicity
and the finite and infinite values used to apply the ray conjugation rules.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 15.
-/

public section

/-- For `p > 1`, the normalized power profile `z ↦ (1 / p) * phiPow p z` is monotone,
sends `⊤` to `⊤`, and is finite at some positive real. -/
lemma gPow_basic {p : ℝ} (hp : 1 < p) :
    Monotone (fun z : EReal => ((1 / p : ℝ) : EReal) * phiPow p z) ∧
      (fun z : EReal => ((1 / p : ℝ) : EReal) * phiPow p z) ⊤ = ⊤ ∧
        ∃ ζ : ℝ, 0 < ζ ∧
          (fun z : EReal => ((1 / p : ℝ) : EReal) * phiPow p z) (ζ : EReal) ≠ ⊤ ∧
          (fun z : EReal => ((1 / p : ℝ) : EReal) * phiPow p z) (ζ : EReal) ≠ ⊥ := by
  classical
  set gPow : EReal → EReal := fun z => ((1 / p : ℝ) : EReal) * phiPow p z
  have hp0 : 0 < (1 / p : ℝ) := by
    have : 0 < p := by linarith
    exact one_div_pos.mpr this
  have hg_mono : Monotone gPow := by
    have hphi_mono : Monotone (phiPow p) := phiPow_mono (r := p) (by linarith)
    intro a b hab
    have hphi : phiPow p a ≤ phiPow p b := hphi_mono hab
    have hnonneg : (0 : EReal) ≤ ((1 / p : ℝ) : EReal) := by
      exact_mod_cast (le_of_lt hp0)
    simpa [gPow] using (mul_le_mul_of_nonneg_left hphi hnonneg)
  have hg_top : gPow ⊤ = ⊤ := by
    have hmul_top : ((p⁻¹ : ℝ) : EReal) * (⊤ : EReal) = (⊤ : EReal) := by
      simpa [one_div] using (EReal.coe_mul_top_of_pos hp0)
    simp [gPow, phiPow, one_div, hmul_top]
  have hζ :
      ∃ ζ : ℝ, 0 < ζ ∧ gPow (ζ : EReal) ≠ ⊤ ∧ gPow (ζ : EReal) ≠ ⊥ := by
    refine ⟨1, by norm_num, ?_, ?_⟩
    ·
      have h1_ne_top : (1 : EReal) ≠ ⊤ := EReal.coe_ne_top 1
      have h1_ne_bot : (1 : EReal) ≠ ⊥ := EReal.coe_ne_bot 1
      have hval : gPow (1 : EReal) = ((1 / p : ℝ) : EReal) := by
        simp [gPow, phiPow, h1_ne_top, h1_ne_bot]
      intro htop
      have htop' := htop
      simp [hval] at htop'
    ·
      have h1_ne_top : (1 : EReal) ≠ ⊤ := EReal.coe_ne_top 1
      have h1_ne_bot : (1 : EReal) ≠ ⊥ := EReal.coe_ne_bot 1
      have hval : gPow (1 : EReal) = ((1 / p : ℝ) : EReal) := by
        simp [gPow, phiPow, h1_ne_top, h1_ne_bot]
      intro hbot
      have hbot' := hbot
      simp [hval] at hbot'
  refine ⟨hg_mono, ?_, hζ⟩
  simpa [gPow] using hg_top

/-- For conjugate exponents `p > 1` and `q`, the nonnegative-ray monotone conjugate of
`z ↦ (1 / p) * phiPow p z` equals `s ↦ (1 / q) * phiPow q s` on nonnegative inputs. -/
lemma monotoneConjugateERealNonneg_gPow_eq_one_div_q_phiPow {p q : ℝ} (hp : 1 < p)
    (hpq : (1 / p) + (1 / q) = 1) {s : EReal} (hs : 0 ≤ s) :
    monotoneConjugateERealNonneg (fun z : EReal => ((1 / p : ℝ) : EReal) * phiPow p z) s =
      ((1 / q : ℝ) : EReal) * phiPow q s := by
  classical
  set gPow : EReal → EReal := fun z => ((1 / p : ℝ) : EReal) * phiPow p z
  have hpq' : p.HolderConjugate q := by
    refine (Real.holderConjugate_iff).2 ?_
    refine ⟨hp, ?_⟩
    simpa [one_div] using hpq
  have hq_pos : 0 < q := hpq'.symm.pos
  have hq_pos' : 0 < (1 / q : ℝ) := one_div_pos.mpr hq_pos
  by_cases hst : s = ⊤
  ·
    have hζ :
        ∃ ζ : ℝ, 0 < ζ ∧ gPow (ζ : EReal) ≠ ⊤ ∧ gPow (ζ : EReal) ≠ ⊥ := by
      simpa [gPow] using (gPow_basic (p := p) hp).2.2
    have htop : monotoneConjugateERealNonneg gPow ⊤ = ⊤ :=
      monotoneConjugateERealNonneg_top_of_exists_finite (g := gPow) hζ
    have hmul_top : ((q⁻¹ : ℝ) : EReal) * (⊤ : EReal) = (⊤ : EReal) := by
      simpa [one_div] using (EReal.coe_mul_top_of_pos hq_pos')
    simp [hst, htop, phiPow, hmul_top, one_div]
  ·
    have hs_bot : s ≠ (⊥ : EReal) := by
      intro hbot
      have hs' := hs
      simp [hbot] at hs'
    set sr : ℝ := s.toReal
    have hs_coe : (sr : EReal) = s := by
      simpa [sr] using (EReal.coe_toReal (x := s) hst hs_bot)
    have hs_nonneg : 0 ≤ sr := by
      have : (0 : EReal) ≤ (sr : EReal) := by simpa [hs_coe] using hs
      exact (EReal.coe_le_coe_iff).1 this
    have hphi_s : phiPow q s = ((Real.rpow sr q : ℝ) : EReal) := by
      simp [phiPow, hst, hs_bot, max_eq_left hs_nonneg, sr]
    have hle :
        monotoneConjugateERealNonneg gPow s ≤ ((1 / q : ℝ) : EReal) * phiPow q s := by
      unfold monotoneConjugateERealNonneg
      refine sSup_le ?_
      rintro _ ⟨t, ht, rfl⟩
      by_cases ht_top : t = ⊤
      ·
        have hgtop : gPow t = ⊤ := by
          simpa [gPow, ht_top] using (gPow_basic (p := p) hp).2.1
        have hbot : t * s - gPow t = (⊥ : EReal) := by
          simp [hgtop, sub_eq_add_neg, EReal.neg_top, EReal.add_bot]
        simp [hbot]
      ·
        have ht_bot : t ≠ (⊥ : EReal) := by
          intro hbot
          have ht' := ht
          simp [hbot] at ht'
        set tr : ℝ := t.toReal
        have ht_coe : (tr : EReal) = t := by
          simpa [tr] using (EReal.coe_toReal (x := t) ht_top ht_bot)
        have ht_nonneg : 0 ≤ tr := by
          have : (0 : EReal) ≤ (tr : EReal) := by simpa [ht_coe] using ht
          exact (EReal.coe_le_coe_iff).1 this
        have hphi_t : phiPow p t = ((Real.rpow tr p : ℝ) : EReal) := by
          simp [phiPow, ht_top, ht_bot, max_eq_left ht_nonneg, tr]
        have hterm_le_real :
            tr * sr - (1 / p) * Real.rpow tr p ≤ (1 / q) * Real.rpow sr q := by
          have hyoung :
              tr * sr ≤ (1 / p) * Real.rpow tr p + (1 / q) * Real.rpow sr q := by
            simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
              (Real.young_inequality_of_nonneg (a := tr) (b := sr) ht_nonneg hs_nonneg hpq')
          linarith
        have hterm_le :
            ((tr * sr - (1 / p) * Real.rpow tr p : ℝ) : EReal) ≤
              ((1 / q) * Real.rpow sr q : ℝ) := by
          exact_mod_cast hterm_le_real
        have hterm :
            t * s - gPow t =
              ((tr * sr - (1 / p) * Real.rpow tr p : ℝ) : EReal) := by
          calc
            t * s - gPow t =
                ((tr : ℝ) : EReal) * ((sr : ℝ) : EReal) - ((1 / p : ℝ) : EReal) * phiPow p t := by
              simp [gPow, ht_coe.symm, hs_coe.symm]
            _ = ((tr : ℝ) : EReal) * ((sr : ℝ) : EReal) -
                ((1 / p : ℝ) : EReal) * ((Real.rpow tr p : ℝ) : EReal) := by
              simp [hphi_t]
            _ = ((tr * sr - (1 / p) * Real.rpow tr p : ℝ) : EReal) := by
              simp [EReal.coe_mul, EReal.coe_sub]
        have hterm' :
            t * s - gPow t ≤ ((1 / q : ℝ) : EReal) * phiPow q s := by
          calc
            t * s - gPow t =
                ((tr * sr - (1 / p) * Real.rpow tr p : ℝ) : EReal) := hterm
            _ ≤ ((1 / q) * Real.rpow sr q : ℝ) := hterm_le
            _ = ((1 / q : ℝ) : EReal) * phiPow q s := by
              simp [hphi_s, EReal.coe_mul]
        exact hterm'
    have hge :
        ((1 / q : ℝ) : EReal) * phiPow q s ≤ monotoneConjugateERealNonneg gPow s := by
      set t0 : ℝ := Real.rpow sr (q - 1)
      have ht0_nonneg : 0 ≤ t0 := Real.rpow_nonneg hs_nonneg _
      have ht0_nonneg' : (0 : EReal) ≤ (t0 : EReal) := by exact_mod_cast ht0_nonneg
      have hterm_le :
          (t0 : EReal) * s - gPow (t0 : EReal) ≤ monotoneConjugateERealNonneg gPow s :=
        term_le_monotoneConjugateERealNonneg (g := gPow) (s := s) (t := (t0 : EReal))
          ht0_nonneg'
      have hterm_eq_real :
          t0 * sr - (1 / p) * Real.rpow t0 p = (1 / q) * Real.rpow sr q := by
        by_cases hsr0 : sr = 0
        ·
          have hp_pos : 0 < p := by linarith
          have hpne : p ≠ 0 := ne_of_gt hp_pos
          have hqne : q ≠ 0 := ne_of_gt hq_pos
          have hq1ne : q - 1 ≠ 0 := by
            have : 0 < q - 1 := by linarith [hpq'.symm.lt]
            exact ne_of_gt this
          have ht0 : t0 = 0 := by
            simp [t0, hsr0, Real.zero_rpow hq1ne]
          simp [hsr0, ht0, hpne, hqne, Real.zero_rpow]
        ·
          have hsr_pos : 0 < sr := lt_of_le_of_ne hs_nonneg (Ne.symm hsr0)
          have hmul : t0 * sr = Real.rpow sr q := by
            calc
              t0 * sr = Real.rpow sr (q - 1) * sr := by simp [t0]
              _ = Real.rpow sr (q - 1) * Real.rpow sr 1 := by simp [Real.rpow_one]
              _ = Real.rpow sr ((q - 1) + 1) := by
                simpa using (Real.rpow_add hsr_pos (q - 1) 1).symm
              _ = Real.rpow sr q := by ring_nf
          have hpow : Real.rpow t0 p = Real.rpow sr q := by
            have hconj : (q - 1) * p = q := by
              simpa using hpq'.symm.sub_one_mul_conj
            calc
              Real.rpow t0 p = Real.rpow sr ((q - 1) * p) := by
                simpa [t0] using
                  (Real.rpow_mul (x := sr) (hx := hs_nonneg) (y := q - 1) (z := p)).symm
              _ = Real.rpow sr q := by simp [hconj]
          have hqeq : 1 - 1 / p = 1 / q := by linarith [hpq]
          calc
            t0 * sr - (1 / p) * Real.rpow t0 p =
                Real.rpow sr q - (1 / p) * Real.rpow sr q := by
                  rw [hmul, hpow]
            _ = (1 - 1 / p) * Real.rpow sr q := by ring_nf
            _ = (1 / q) * Real.rpow sr q := by rw [hqeq]
      have hterm_eq :
          (t0 : EReal) * s - gPow (t0 : EReal) = ((1 / q : ℝ) : EReal) * phiPow q s := by
        have hphi_t0 : phiPow p (t0 : EReal) = ((Real.rpow t0 p : ℝ) : EReal) := by
          have ht0_ne_top : (t0 : EReal) ≠ ⊤ := EReal.coe_ne_top _
          have ht0_ne_bot : (t0 : EReal) ≠ ⊥ := EReal.coe_ne_bot _
          simp [phiPow, ht0_ne_top, ht0_ne_bot, max_eq_left ht0_nonneg, EReal.toReal_coe]
        have hterm_eq' :
            ((t0 * sr - (1 / p) * Real.rpow t0 p : ℝ) : EReal) =
              ((1 / q) * Real.rpow sr q : ℝ) := by
          exact_mod_cast hterm_eq_real
        calc
          (t0 : EReal) * s - gPow (t0 : EReal) =
              ((t0 * sr - (1 / p) * Real.rpow t0 p : ℝ) : EReal) := by
            simp [gPow, hs_coe.symm, hphi_t0, EReal.coe_mul, EReal.coe_sub]
          _ = ((1 / q) * Real.rpow sr q : ℝ) := hterm_eq'
          _ = ((1 / q : ℝ) : EReal) * phiPow q s := by
            simp [hphi_s, EReal.coe_mul]
      simpa [hterm_eq] using hterm_le
    exact le_antisymm hle hge
