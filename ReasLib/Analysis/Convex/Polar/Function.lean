/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yijie Wang, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.ExtendedIndicator
public import ReasLib.Analysis.Convex.Gauge.Polar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Polar functions

The polar at a dual vector is the extended-real infimum of the nonnegative
multipliers for which the dot product with each primal vector is at most
one plus the multiplier times the primal function value. The polar is
nonnegative and vanishes at the origin.

This construction recovers the polar gauge of a gauge and sends the
extended indicator of a set to the extended indicator of its unit polar.
The module also proves the dot-product bound using the polar value as
multiplier when both relevant function values are below `⊤`.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 15.
-/

public section

open scoped BigOperators Matrix Pointwise

/-- The polar of an extended-real-valued coordinate function `f` at `xStar` is the
infimum of nonnegative extended-real multipliers `μ` such that
`⟪x, xStar⟫ ≤ 1 + μ * f x` for every `x`. This gives the polar gauge when `f`
is a gauge, and the extended indicator of the polar set when `f` is a set indicator. -/
@[expose] noncomputable def polarConvex {n : ℕ} (f : (Fin n → ℝ) → EReal) (xStar : Fin n → ℝ) : EReal :=
  sInf
    {μStar : EReal |
      0 ≤ μStar ∧
        ∀ x : Fin n → ℝ, ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ (1 : EReal) + μStar * f x}

/-- The polar of any extended-real-valued coordinate function is nonnegative. -/
theorem polarConvex.nonneg {n : ℕ} (f : (Fin n → ℝ) → EReal) (xStar : Fin n → ℝ) :
    0 ≤ polarConvex f xStar :=
  le_sInf fun _ hμ ↦ hμ.1

/-- The polar of any extended-real-valued coordinate function vanishes at the origin. -/
theorem polarConvex.zero {n : ℕ} (f : (Fin n → ℝ) → EReal) :
    polarConvex f (0 : Fin n → ℝ) = 0 := by
  refine le_antisymm ?_ (polarConvex.nonneg f 0)
  unfold polarConvex
  refine sInf_le ⟨le_rfl, ?_⟩
  intro x
  simp

/-- A `polarConvex` feasible multiplier is feasible for the polar gauge of a gauge. -/

private lemma polarConvex_feasible_imp_polarGauge_feasible {n : ℕ}
    {f : (Fin n → ℝ) → EReal} (hf : IsGauge f) {xStar : Fin n → ℝ} {μ : EReal}
    (hμ :
      0 ≤ μ ∧
        ∀ x : Fin n → ℝ, ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ (1 : EReal) + μ * f x) :
    0 ≤ μ ∧ ∀ x : Fin n → ℝ, ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ μ * f x := by
  refine ⟨hμ.1, ?_⟩
  intro x
  by_cases htop : μ * f x = ⊤
  · simp [htop]
  have hnonneg : (0 : EReal) ≤ μ * f x := EReal.mul_nonneg hμ.1 (hf.2.1 x)
  have hbot : μ * f x ≠ (⊥ : EReal) := by
    intro hbot
    have h0le' : (0 : EReal) ≤ (⊥ : EReal) := by
      convert hnonneg using 1; simp [hbot]
    have h0eq : (0 : EReal) = (⊥ : EReal) := (le_bot_iff).1 h0le'
    have h0ne : (0 : EReal) ≠ (⊥ : EReal) := by simp
    exact h0ne h0eq
  set b : ℝ := (μ * f x).toReal
  have hb : (b : EReal) = μ * f x := by
    simpa [b] using (EReal.coe_toReal (x := μ * f x) htop hbot)
  have hle_real : (x ⬝ᵥ xStar : ℝ) ≤ b := by
    refine le_of_forall_pos_le_add ?_
    intro ε hε
    set t : ℝ := 1 / ε
    have ht0 : 0 ≤ t := by
      have hε0 : 0 ≤ ε := le_of_lt hε
      exact one_div_nonneg.mpr hε0
    have htpos : 0 < t := by
      exact one_div_pos.mpr hε
    have hineq := hμ.2 (t • x)
    have hdot : (t • x ⬝ᵥ xStar : ℝ) = t * (x ⬝ᵥ xStar : ℝ) := by
      simp [smul_eq_mul, smul_dotProduct]
    have hfhom : f (t • x) = (t : EReal) * f x := by
      simpa using (hf.2.2.1 x t ht0)
    have hmul : μ * f (t • x) = (t : EReal) * (μ * f x) := by
      calc
        μ * f (t • x) = μ * ((t : EReal) * f x) := by simp [hfhom]
        _ = (t : EReal) * (μ * f x) := by
          simp [mul_assoc, mul_comm]
    have hineq' :
        ((t * (x ⬝ᵥ xStar : ℝ) : ℝ) : EReal) ≤ ((1 + t * b : ℝ) : EReal) := by
      have hright :
          ((1 + t * b : ℝ) : EReal) = (1 : EReal) + (t : EReal) * (b : EReal) := by
        simp [EReal.coe_add, EReal.coe_mul]
      have hineq1 :
          ((t * (x ⬝ᵥ xStar : ℝ) : ℝ) : EReal) ≤
            (1 : EReal) + (t : EReal) * (b : EReal) := by
        simpa [hdot, hmul, hb] using hineq
      simpa [hright] using hineq1
    have hineq_real : t * (x ⬝ᵥ xStar : ℝ) ≤ 1 + t * b :=
      (EReal.coe_le_coe_iff).1 hineq'
    have htne : t ≠ 0 := ne_of_gt htpos
    have hmul' :
        (x ⬝ᵥ xStar : ℝ) ≤ t⁻¹ + b := by
      have hmul :=
        mul_le_mul_of_nonneg_left hineq_real (le_of_lt (inv_pos.mpr htpos))
      simpa [mul_add, mul_assoc, inv_mul_cancel, htne] using hmul
    simpa [t, one_div, add_comm, add_left_comm, add_assoc] using hmul'
  have hle : ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ (b : EReal) :=
    (EReal.coe_le_coe_iff).2 hle_real
  simpa [hb] using hle

/-- if `f` is a gauge, then its polar (as in `polarConvex`) agrees with
the polar gauge `polarGauge`. -/

theorem polarConvex.eq_polarGauge {n : ℕ} {f : (Fin n → ℝ) → EReal} (hf : IsGauge f) :
    polarConvex f = polarGauge f := by
  funext xStar
  unfold polarConvex polarGauge
  apply le_antisymm
  · refine le_sInf ?_
    intro μ hμ
    have hμ' :
        0 ≤ μ ∧
          ∀ x : Fin n → ℝ,
            ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ (1 : EReal) + μ * f x := by
      refine ⟨hμ.1, ?_⟩
      intro x
      have h0 : (0 : EReal) ≤ (1 : EReal) := by
        exact_mod_cast (show (0 : ℝ) ≤ (1 : ℝ) by norm_num)
      calc
        ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ μ * f x := hμ.2 x
        _ ≤ (1 : EReal) + μ * f x := le_add_of_nonneg_left h0
    exact sInf_le hμ'
  · refine le_sInf ?_
    intro μ hμ
    exact
      sInf_le
        (polarConvex_feasible_imp_polarGauge_feasible (f := f) hf (xStar := xStar) hμ)

/-- The polar of the extended indicator of any coordinate set `C` is the extended
indicator of its polar set `{xStar | ∀ x ∈ C, ⟪x, xStar⟫ ≤ 1}`. -/
theorem polarConvex.extendedIndicator {n : ℕ} (C : Set (Fin n → ℝ)) :
    let Cpolar : Set (Fin n → ℝ) := {xStar | ∀ x ∈ C, ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ (1 : EReal)}
    polarConvex (_root_.extendedIndicator C) = _root_.extendedIndicator Cpolar := by
  classical
  intro Cpolar
  funext xStar
  by_cases hxStar : xStar ∈ Cpolar
  · have hxStar' :
        ∀ x ∈ C, ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ (1 : EReal) := by
        simpa [Cpolar] using hxStar
    let M : Set EReal :=
      {μStar : EReal |
        0 ≤ μStar ∧
          ∀ x : Fin n → ℝ,
            ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ (1 : EReal) + μStar * _root_.extendedIndicator C x}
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
          · have hinner : ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ (1 : EReal) := hxStar' x hx
            simpa [extendedIndicator_of_mem hx] using hinner
          · have htop : ((z : ℝ) : EReal) * (⊤ : EReal) = ⊤ := by
              simpa using (EReal.coe_mul_top_of_pos (x := z) hzpos)
            have htop' : (1 : EReal) + ((z : ℝ) : EReal) * (⊤ : EReal) = ⊤ := by
              have hne : (1 : EReal) ≠ (⊥ : EReal) := EReal.coe_ne_bot (1 : ℝ)
              have htop'' : (1 : EReal) + (⊤ : EReal) = ⊤ :=
                (EReal.add_top_iff_ne_bot (x := (1 : EReal))).2 hne
              simpa [htop] using htop''
            have hle_top : ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ (⊤ : EReal) := le_top
            have hle' :
                ((x ⬝ᵥ xStar : ℝ) : EReal) ≤
                  (1 : EReal) + ((z : ℝ) : EReal) * (⊤ : EReal) := by
              simp [htop']
            simpa [extendedIndicator_of_not_mem hx, htop] using hle'
      exact sInf_le hzmem
    have hEq : sInf M = (0 : EReal) := le_antisymm hle0 h0le
    have hpol : polarConvex (_root_.extendedIndicator C) xStar = (0 : EReal) := by
      simp [polarConvex, M, hEq]
    have hRhs : _root_.extendedIndicator Cpolar xStar = (0 : EReal) := by
      simp [extendedIndicator_of_mem hxStar]
    simp [hpol, hRhs]
  · have hxStar' :
        ¬ ∀ x ∈ C, ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ (1 : EReal) := by
        simpa [Cpolar] using hxStar
    push Not at hxStar'
    rcases hxStar' with ⟨x0, hx0C, hx0gt⟩
    let M : Set EReal :=
      {μStar : EReal |
        0 ≤ μStar ∧
          ∀ x : Fin n → ℝ,
            ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ (1 : EReal) + μStar * _root_.extendedIndicator C x}
    have hMempty : M = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro μ hμ
      have hineq : ((x0 ⬝ᵥ xStar : ℝ) : EReal) ≤ (1 : EReal) := by
        simpa [extendedIndicator_of_mem hx0C] using hμ.2 x0
      exact (not_le_of_gt hx0gt) hineq
    have hpol : polarConvex (_root_.extendedIndicator C) xStar = (⊤ : EReal) := by
      simp [polarConvex, M, hMempty]
    have hRhs : _root_.extendedIndicator Cpolar xStar = (⊤ : EReal) := by
      simp [extendedIndicator_of_not_mem hxStar]
    simp [hpol, hRhs]

/-- whenever `x ∈ dom f` and `x⋆ ∈ dom fᵒ`,
`⟪x, x⋆⟫ ≤ 1 + f x * fᵒ x⋆`. -/

theorem inner_le_one_add_mul_polarConvex {n : ℕ} (f : (Fin n → ℝ) → EReal) (x xStar : Fin n → ℝ)
    (hx : f x ≠ ⊤) (hxStar : polarConvex f xStar ≠ ⊤) :
    ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ (1 : EReal) + f x * polarConvex f xStar := by
  classical
  let M : Set EReal :=
    {μStar : EReal |
      0 ≤ μStar ∧
        ∀ x : Fin n → ℝ, ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ (1 : EReal) + μStar * f x}
  have hMne : M.Nonempty := by
    by_cases hMempty : M = ∅
    · have htop : polarConvex f xStar = ⊤ := by
        simp [polarConvex, M, hMempty]
      exact (hxStar htop).elim
    · exact Set.nonempty_iff_ne_empty.mpr hMempty
  have h0le : (0 : EReal) ≤ sInf M := by
    refine le_sInf ?_
    intro μ hμ
    exact hμ.1
  have hbot : sInf M ≠ (⊥ : EReal) := by
    intro hbot
    have h0le' : (0 : EReal) ≤ (⊥ : EReal) := by
      convert h0le using 1; simp [hbot]
    have h0eq : (0 : EReal) = (⊥ : EReal) := (le_bot_iff).1 h0le'
    have h0ne : (0 : EReal) ≠ (⊥ : EReal) := by simp
    exact h0ne h0eq
  set p : EReal := sInf M
  have hp : polarConvex f xStar = p := by
    simp [polarConvex, M, p]
  cases hfx : f x using EReal.rec with
  | top =>
      exact (hx hfx).elim
  | bot =>
      obtain ⟨μ0, hμ0⟩ := hMne
      have hμ0pos : ¬ 0 < μ0 := by
        intro hμ0pos
        have hmul_bot : μ0 * (⊥ : EReal) = ⊥ := EReal.mul_bot_of_pos hμ0pos
        have hineq : ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ (1 : EReal) + μ0 * f x := hμ0.2 x
        have hle_bot : ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ (⊥ : EReal) := by
          convert hineq using 1; simp [hfx, hmul_bot]
        have hbot' : ((x ⬝ᵥ xStar : ℝ) : EReal) = (⊥ : EReal) := (le_bot_iff).1 hle_bot
        exact (EReal.coe_ne_bot _) hbot'
      have hμ0_le : μ0 ≤ (0 : EReal) := le_of_not_gt hμ0pos
      have hμ0_eq : μ0 = (0 : EReal) := le_antisymm hμ0_le hμ0.1
      have h0mem : (0 : EReal) ∈ M := by
        simpa [hμ0_eq] using hμ0
      have hle0 : p ≤ (0 : EReal) := sInf_le h0mem
      have hp_eq : p = (0 : EReal) := le_antisymm hle0 h0le
      have hineq : ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ (1 : EReal) + (0 : EReal) * f x := by
        simpa [hμ0_eq] using hμ0.2 x
      simpa [hp_eq, hfx, mul_comm, hp] using hineq
  | coe r =>
      have hp_top : p ≠ (⊤ : EReal) := by
        simpa [hp] using hxStar
      set pR : ℝ := p.toReal
      have hpR : (pR : EReal) = p := by
        simpa [pR] using (EReal.coe_toReal (x := p) hp_top hbot)
      by_cases hrpos : 0 < r
      · have hle_real : (x ⬝ᵥ xStar : ℝ) ≤ 1 + r * pR := by
          refine le_of_forall_pos_le_add ?_
          intro ε hε
          set ε' : ℝ := ε / r
          have hε' : 0 < ε' := by
            exact (div_pos hε hrpos)
          have hp_lt : p < ((pR + ε') : ℝ) := by
            have hp_lt' : (pR : EReal) < ((pR + ε') : ℝ) := by
              exact_mod_cast (by linarith [hε'])
            simpa [hpR] using hp_lt'
          rcases (sInf_lt_iff).1 hp_lt with ⟨μ, hμM, hμlt⟩
          have hμ0 : 0 ≤ μ := hμM.1
          have hμtop : μ ≠ ⊤ := by
            exact ne_of_lt (lt_of_lt_of_le hμlt le_top)
          have hμbot : μ ≠ (⊥ : EReal) := by
            intro hμbot
            have h0le' : (0 : EReal) ≤ (⊥ : EReal) := by
              convert hμ0 using 1; simp [hμbot]
            have h0eq : (0 : EReal) = (⊥ : EReal) := (le_bot_iff).1 h0le'
            have h0ne : (0 : EReal) ≠ (⊥ : EReal) := by simp
            exact h0ne h0eq
          set μR : ℝ := μ.toReal
          have hμR : (μR : EReal) = μ := by
            simpa [μR] using (EReal.coe_toReal (x := μ) hμtop hμbot)
          have hμltR : μR < pR + ε' := by
            have hμlt' : (μR : EReal) < (pR + ε' : ℝ) := by
              simpa [hμR] using hμlt
            exact (EReal.coe_lt_coe_iff).1 hμlt'
          have hineqE : ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ (1 : EReal) + μ * f x := hμM.2 x
          have hineqE' :
              ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ (1 : EReal) + μ * (r : EReal) := by
            simpa [hfx] using hineqE
          have hineqR : (x ⬝ᵥ xStar : ℝ) ≤ 1 + μR * r := by
            have hineqE'' :
                ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ ((1 + μR * r : ℝ) : EReal) := by
              simpa [hμR, EReal.coe_add, EReal.coe_mul, mul_comm, mul_left_comm, mul_assoc] using
                hineqE'
            exact (EReal.coe_le_coe_iff).1 hineqE''
          have hleR : 1 + μR * r ≤ 1 + (pR + ε') * r := by
            nlinarith [hμltR, hrpos]
          have hstep : 1 + (pR + ε') * r = (1 + r * pR) + ε := by
            calc
              1 + (pR + ε') * r = 1 + (pR * r + ε' * r) := by ring
              _ = 1 + (r * pR) + ε := by
                have hrne : r ≠ 0 := ne_of_gt hrpos
                have hε' : ε' * r = ε := by
                  simp [ε', div_eq_mul_inv, hrne]
                simp [hε', mul_comm, add_left_comm, add_comm]
              _ = (1 + r * pR) + ε := by ring
          have hcalc : (x ⬝ᵥ xStar : ℝ) ≤ (1 + r * pR) + ε := by
            calc
              (x ⬝ᵥ xStar : ℝ) ≤ 1 + μR * r := hineqR
              _ ≤ 1 + (pR + ε') * r := hleR
              _ = (1 + r * pR) + ε := hstep
          exact hcalc
        have hleE : ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ ((1 + r * pR : ℝ) : EReal) := by
          exact_mod_cast hle_real
        have hgoal :
            ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ (1 : EReal) + (r : EReal) * p := by
          simpa [hpR, EReal.coe_add, EReal.coe_mul, mul_comm, mul_left_comm, mul_assoc] using hleE
        simpa [hfx, hp] using hgoal
      · have hrle : r ≤ 0 := le_of_not_gt hrpos
        have hp_lt : p < ((pR + 1) : ℝ) := by
          have hp_lt' : (pR : EReal) < ((pR + 1) : ℝ) := by
            exact_mod_cast (by linarith)
          simpa [hpR] using hp_lt'
        rcases (sInf_lt_iff).1 hp_lt with ⟨μ, hμM, hμlt⟩
        have hμ0 : 0 ≤ μ := hμM.1
        have hμtop : μ ≠ ⊤ := by
          exact ne_of_lt (lt_of_lt_of_le hμlt le_top)
        have hμbot : μ ≠ (⊥ : EReal) := by
          intro hμbot
          have h0le' : (0 : EReal) ≤ (⊥ : EReal) := by
            convert hμ0 using 1; simp [hμbot]
          have h0eq : (0 : EReal) = (⊥ : EReal) := (le_bot_iff).1 h0le'
          have h0ne : (0 : EReal) ≠ (⊥ : EReal) := by simp
          exact h0ne h0eq
        set μR : ℝ := μ.toReal
        have hμR : (μR : EReal) = μ := by
          simpa [μR] using (EReal.coe_toReal (x := μ) hμtop hμbot)
        have hpleμ : p ≤ μ := sInf_le hμM
        have hpleμR : pR ≤ μR := by
          have hpleμ' : (pR : EReal) ≤ (μR : EReal) := by
            simpa [hpR, hμR] using hpleμ
          exact (EReal.coe_le_coe_iff).1 hpleμ'
        have hineqE : ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ (1 : EReal) + μ * f x := hμM.2 x
        have hineqE' :
            ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ (1 : EReal) + μ * (r : EReal) := by
          simpa [hfx] using hineqE
        have hineqR : (x ⬝ᵥ xStar : ℝ) ≤ 1 + μR * r := by
          have hineqE'' :
              ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ ((1 + μR * r : ℝ) : EReal) := by
            simpa [hμR, EReal.coe_add, EReal.coe_mul, mul_comm, mul_left_comm, mul_assoc] using
              hineqE'
          exact (EReal.coe_le_coe_iff).1 hineqE''
        have hmulR : r * μR ≤ r * pR := by
          exact mul_le_mul_of_nonpos_left hpleμR hrle
        have hleR : 1 + μR * r ≤ 1 + r * pR := by
          have hmulR' : μR * r ≤ pR * r := by
            nlinarith [hmulR]
          nlinarith [hmulR']
        have hleE : ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ ((1 + r * pR : ℝ) : EReal) := by
          exact_mod_cast (le_trans hineqR hleR)
        have hgoal :
            ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ (1 : EReal) + (r : EReal) * p := by
          simpa [hpR, EReal.coe_add, EReal.coe_mul, mul_comm, mul_left_comm, mul_assoc] using hleE
        simpa [hfx, hp] using hgoal
