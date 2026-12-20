/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yijie Wang, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Gauge.Polar
public import ReasLib.Analysis.Convex.Conjugate.Indicator
import Mathlib.Tactic.Push

/-!
# Polar gauges of extended-real indicators

The polar gauge of an extended-real indicator is zero where all dot products
with the indicated set are nonpositive and positive infinity elsewhere. For a
convex cone containing the origin, the Fenchel conjugate of the indicator agrees
with this polar gauge. Both are the indicator of the negative polar cone.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 15.
-/

public section

open scoped Matrix

/-- If a member of `C` pairs positively with `xStar`, the polar gauge of the extended
indicator of `C` is `⊤` at `xStar`. -/
lemma polarGauge_extendedIndicator_eq_top_of_not_nonpos {n : ℕ}
    (C : Set (Fin n → ℝ)) {xStar : Fin n → ℝ}
    (hxStar : ¬ ∀ x ∈ C, (x ⬝ᵥ xStar : ℝ) ≤ 0) :
    polarGauge (extendedIndicator C) xStar = ⊤ := by
  classical
  push Not at hxStar
  rcases hxStar with ⟨x0, hx0K, hx0pos⟩
  let M : Set EReal :=
    {μ : EReal |
      0 ≤ μ ∧
        ∀ x : Fin n → ℝ,
          ((x ⬝ᵥ xStar : ℝ) : EReal) ≤
            μ * extendedIndicator C x}
  have hMempty : M = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro μ hμ
    have hineq : ((x0 ⬝ᵥ xStar : ℝ) : EReal) ≤ (0 : EReal) := by
      simpa [hx0K] using hμ.2 x0
    have hposE : (0 : EReal) < ((x0 ⬝ᵥ xStar : ℝ) : EReal) := by
      simpa using (EReal.coe_lt_coe_iff.2 hx0pos)
    exact (not_lt_of_ge hineq) hposE
  simp [polarGauge, M, hMempty]

/-- If every member of `C` pairs nonpositively with `xStar`, the polar gauge of the
extended indicator of `C` vanishes at `xStar`. -/
lemma polarGauge_extendedIndicator_eq_zero_of_nonpos {n : ℕ}
    (C : Set (Fin n → ℝ)) {xStar : Fin n → ℝ}
    (hxStar : ∀ x ∈ C, (x ⬝ᵥ xStar : ℝ) ≤ 0) :
    polarGauge (extendedIndicator C) xStar = 0 := by
  classical
  let M : Set EReal :=
    {μ : EReal |
      0 ≤ μ ∧
        ∀ x : Fin n → ℝ,
          ((x ⬝ᵥ xStar : ℝ) : EReal) ≤
            μ * extendedIndicator C x}
  have h0le : (0 : EReal) ≤ sInf M := by
    refine le_sInf ?_
    intro μ hμ
    exact hμ.1
  have hle0 : sInf M ≤ (0 : EReal) := by
    refine (EReal.le_of_forall_lt_iff_le (x := (0 : EReal)) (y := sInf M)).1 ?_
    intro z hz
    have hzpos : (0 : ℝ) < z := by
      simpa using hz
    have hzmem : (z : EReal) ∈ M := by
      refine ⟨?_, ?_⟩
      · exact_mod_cast (le_of_lt hzpos)
      · intro x
        by_cases hx : x ∈ C
        · have hinner : (x ⬝ᵥ xStar : ℝ) ≤ 0 := hxStar x hx
          have hinner' : ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ (0 : EReal) := by
            exact_mod_cast hinner
          simpa [hx] using hinner'
        · have htop :
              ((z : ℝ) : EReal) * (⊤ : EReal) = (⊤ : EReal) := by
            simpa using (EReal.coe_mul_top_of_pos (x := z) hzpos)
          simp [hx, htop]
    exact sInf_le hzmem
  have hEq : sInf M = (0 : EReal) := le_antisymm hle0 h0le
  simp [polarGauge, M, hEq]

/-- The Fenchel conjugate of the indicator of a convex cone containing the origin is `0`
on its negative polar. -/
private lemma ERealConvex.fenchelConjugate_indicator_eq_zero_of_nonpos {n : ℕ} (K : ConvexCone ℝ (Fin n → ℝ)) {xStar : Fin n → ℝ}
    (h0K : (0 : Fin n → ℝ) ∈ (K : Set (Fin n → ℝ)))
    (hxStar : ∀ x ∈ (K : Set (Fin n → ℝ)), (x ⬝ᵥ xStar : ℝ) ≤ 0) :
    ERealConvex.fenchelConjugate (extendedIndicator (K : Set (Fin n → ℝ))) xStar = 0 := by
  rw [ERealConvex.fenchelConjugate_extendedIndicator_eq_sSup]
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨x, hx, rfl⟩
    simpa only [EReal.coe_zero] using (EReal.coe_le_coe_iff.mpr (hxStar x hx))
  · apply le_sSup
    exact ⟨0, h0K, by simp⟩

/-- Outside the polar cone, the conjugate of the indicator is `⊤`. -/
private lemma ERealConvex.fenchelConjugate_indicator_eq_top_of_not_nonpos {n : ℕ} (K : ConvexCone ℝ (Fin n → ℝ)) {xStar : Fin n → ℝ}
    (hxStar : ¬ ∀ x ∈ (K : Set (Fin n → ℝ)), (x ⬝ᵥ xStar : ℝ) ≤ 0) :
    ERealConvex.fenchelConjugate (extendedIndicator (K : Set (Fin n → ℝ))) xStar = ⊤ := by
  rw [ERealConvex.fenchelConjugate_extendedIndicator_eq_sSup]
  push Not at hxStar
  obtain ⟨x, hx, hpos⟩ := hxStar
  refine sSup_eq_top.mpr ?_
  intro b hb
  induction b using EReal.rec with
  | bot => exact ⟨_, ⟨x, hx, rfl⟩, EReal.bot_lt_coe _⟩
  | coe r =>
      obtain ⟨t, ht, hrt⟩ := exists_pos_lt_mul hpos r
      refine ⟨_, ⟨t • x, K.smul_mem ht hx, rfl⟩, ?_⟩
      simpa [dotProduct_comm, dotProduct_smul, smul_eq_mul] using
        (EReal.coe_lt_coe_iff.mpr hrt)
  | top => exact (lt_irrefl _ hb).elim

/-- For a convex cone containing the origin, the polar gauge of its extended indicator
equals its coordinate Fenchel conjugate and the extended indicator of the negative polar cone. -/
theorem polarGauge_indicator_eq_conjugate_and_polarIndicator {n : ℕ}
    (K : ConvexCone ℝ (Fin n → ℝ)) (h0K : (0 : Fin n → ℝ) ∈ (K : Set (Fin n → ℝ))) :
    polarGauge (extendedIndicator (K : Set (Fin n → ℝ))) =
      ERealConvex.fenchelConjugate (extendedIndicator (K : Set (Fin n → ℝ))) ∧
    polarGauge (extendedIndicator (K : Set (Fin n → ℝ))) =
      extendedIndicator {xStar | ∀ x ∈ (K : Set (Fin n → ℝ)), (x ⬝ᵥ xStar : ℝ) ≤ 0} := by
  let Kpolar : Set (Fin n → ℝ) := {y | ∀ x ∈ (K : Set (Fin n → ℝ)), (x ⬝ᵥ y : ℝ) ≤ 0}
  have hconj :
      ERealConvex.fenchelConjugate (extendedIndicator (K : Set (Fin n → ℝ))) =
        extendedIndicator Kpolar := by
    funext xStar
    by_cases hxStar : ∀ x ∈ (K : Set (Fin n → ℝ)), (x ⬝ᵥ xStar : ℝ) ≤ 0
    · rw [extendedIndicator_of_mem (C := Kpolar) (x := xStar) hxStar]
      exact ERealConvex.fenchelConjugate_indicator_eq_zero_of_nonpos K h0K hxStar
    · rw [extendedIndicator_of_not_mem (C := Kpolar) (x := xStar) hxStar]
      exact ERealConvex.fenchelConjugate_indicator_eq_top_of_not_nonpos K hxStar
  have hpolar :
      polarGauge (extendedIndicator (K : Set (Fin n → ℝ))) =
        extendedIndicator Kpolar := by
    funext xStar
    by_cases hxStar : ∀ x ∈ (K : Set (Fin n → ℝ)), (x ⬝ᵥ xStar : ℝ) ≤ 0
    · rw [extendedIndicator_of_mem (C := Kpolar) (x := xStar) hxStar]
      exact polarGauge_extendedIndicator_eq_zero_of_nonpos (K : Set (Fin n → ℝ)) hxStar
    · rw [extendedIndicator_of_not_mem (C := Kpolar) (x := xStar) hxStar]
      exact polarGauge_extendedIndicator_eq_top_of_not_nonpos (K : Set (Fin n → ℝ)) hxStar
  exact ⟨hpolar.trans hconj.symm, hpolar⟩
