/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yijie Wang, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.EReal.Operations
import Mathlib.Data.EReal.Inv
import ReasLib.Data.EReal.RealBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Monotone conjugacy on the extended nonnegative ray

The scalar monotone conjugate takes the supremum of `t * s - g t` over
nonnegative extended-real `t`, including positive infinity. When `g` takes
the value positive infinity at infinity and is finite at some positive real
argument, bounded nonempty sublevels on the nonnegative real ray include
their supremum. The sublevel cutoffs above the value at zero are either all
zero or all positive under the stated finiteness and boundedness hypotheses.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 15.
-/

public section

/-- The monotone conjugate `g⁺` of an extended-real-valued function `g` is
`g⁺(s) = sup_{t ≥ 0} (t * s - g t)`, where the supremum includes `t = ⊤`. -/
@[expose] noncomputable def monotoneConjugateERealNonneg (g : EReal → EReal) (s : EReal) : EReal :=
  sSup ((fun t : EReal => t * s - g t) '' {t : EReal | 0 ≤ t})

/-- The monotone conjugate is monotone in its argument. -/
lemma monotoneConjugateERealNonneg_mono {g : EReal → EReal} :
    Monotone (monotoneConjugateERealNonneg g) := by
  intro s1 s2 hs
  unfold monotoneConjugateERealNonneg
  refine sSup_le ?_
  rintro _ ⟨t, ht, rfl⟩
  have hmul : t * s1 ≤ t * s2 := by
    exact mul_le_mul_of_nonneg_left hs ht
  exact (EReal.sub_le_sub hmul le_rfl).trans (le_sSup ⟨t, ht, rfl⟩)

/-- Each affine term lies below the monotone conjugate. -/
lemma term_le_monotoneConjugateERealNonneg {g : EReal → EReal} {s t : EReal} (ht : 0 ≤ t) :
    t * s - g t ≤ monotoneConjugateERealNonneg g s := by
  unfold monotoneConjugateERealNonneg
  exact le_sSup ⟨t, ht, rfl⟩

/-- The monotone conjugate takes value `⊤` at `⊤` once `g` is finite at some positive point. -/
lemma monotoneConjugateERealNonneg_top_of_exists_finite {g : EReal → EReal}
    (hζ : ∃ ζ : ℝ, 0 < ζ ∧ g (ζ : EReal) ≠ ⊤ ∧ g (ζ : EReal) ≠ ⊥) :
    monotoneConjugateERealNonneg g ⊤ = ⊤ := by
  rcases hζ with ⟨ζ, hζpos, hζtop, hζbot⟩
  have hpos : (0 : EReal) ≤ (ζ : EReal) := by exact_mod_cast (le_of_lt hζpos)
  have hmul : (ζ : EReal) * (⊤ : EReal) = (⊤ : EReal) := by
    have hpos' : (0 : EReal) < (ζ : EReal) := by exact_mod_cast hζpos
    simpa using (EReal.mul_top_of_pos hpos')
  have hterm : (ζ : EReal) * (⊤ : EReal) - g (ζ : EReal) = (⊤ : EReal) := by
    simpa [hmul] using (EReal.top_sub hζtop)
  have hle : (⊤ : EReal) ≤ monotoneConjugateERealNonneg g ⊤ := by
    have h :=
      term_le_monotoneConjugateERealNonneg (g := g) (s := (⊤ : EReal)) (t := (ζ : EReal)) hpos
    simpa [hterm] using h
  exact le_antisymm le_top hle

/-- Real cutoffs for the monotone conjugate are bounded above once `g` is finite at some
positive point. -/
lemma bddAbove_cutoff_real_of_monotoneConjugateERealNonneg_of_exists_finite {g : EReal → EReal}
    (hζ : ∃ ζ : ℝ, 0 < ζ ∧ g (ζ : EReal) ≠ ⊤ ∧ g (ζ : EReal) ≠ ⊥) {αr : ℝ} :
    BddAbove
      {s : ℝ | 0 ≤ s ∧ monotoneConjugateERealNonneg g (s : EReal) ≤ (αr : EReal)} := by
  classical
  rcases hζ with ⟨ζ, hζpos, hζtop, hζbot⟩
  let z : ℝ := (g (ζ : EReal)).toReal
  have hz_coe : (z : EReal) = g (ζ : EReal) := by
    simpa [z] using (EReal.coe_toReal (x := g (ζ : EReal)) hζtop hζbot)
  refine ⟨(αr + z) / ζ, ?_⟩
  intro s hs
  rcases hs with ⟨_hs0, hsα⟩
  have hterm :
      (ζ : EReal) * (s : EReal) - g (ζ : EReal) ≤
        monotoneConjugateERealNonneg g (s : EReal) :=
    term_le_monotoneConjugateERealNonneg (g := g) (s := (s : EReal)) (t := (ζ : EReal))
      (by exact_mod_cast (le_of_lt hζpos))
  have hle : (ζ : EReal) * (s : EReal) - g (ζ : EReal) ≤ (αr : EReal) :=
    hterm.trans hsα
  have hle' : ζ * s - z ≤ αr := by
    have hle'' : ((ζ * s - z) : EReal) ≤ (αr : EReal) := by
      simpa [hz_coe] using hle
    exact (EReal.coe_le_coe_iff).1 hle''
  have hineq : s * ζ ≤ αr + z := by
    nlinarith
  have hbound : s ≤ (αr + z) / ζ := by
    exact (le_div_iff₀ hζpos).2 hineq
  exact hbound

/-- The cutoff for a monotone conjugate lies in its real sublevel. -/
lemma csSup_cutoff_mem_sublevel_monotoneConjugateERealNonneg {g : EReal → EReal}
    (hg_top : g ⊤ = ⊤) {αr : ℝ}
    (hA_bdd : BddAbove
      {s : ℝ | 0 ≤ s ∧ monotoneConjugateERealNonneg g (s : EReal) ≤ (αr : EReal)})
    (hA_nonempty :
      ({s : ℝ | 0 ≤ s ∧ monotoneConjugateERealNonneg g (s : EReal) ≤ (αr : EReal)}).Nonempty) :
    0 ≤ (sSup
      {s : ℝ | 0 ≤ s ∧ monotoneConjugateERealNonneg g (s : EReal) ≤ (αr : EReal)} : ℝ) ∧
      monotoneConjugateERealNonneg g
          ((sSup {s : ℝ | 0 ≤ s ∧
            monotoneConjugateERealNonneg g (s : EReal) ≤ (αr : EReal)} : ℝ) : EReal)
        ≤ (αr : EReal) := by
  classical
  let A : Set ℝ :=
    {s : ℝ | 0 ≤ s ∧ monotoneConjugateERealNonneg g (s : EReal) ≤ (αr : EReal)}
  let rα : ℝ := sSup A
  have hr_nonneg : 0 ≤ rα := by
    rcases hA_nonempty with ⟨s, hs⟩
    have hs_le : s ≤ rα := le_csSup hA_bdd (by simpa [A] using hs)
    exact le_trans hs.1 hs_le
  have hA0 : monotoneConjugateERealNonneg g (0 : EReal) ≤ (αr : EReal) := by
    rcases hA_nonempty with ⟨s, hs⟩
    have hs0 : 0 ≤ s := hs.1
    have hmon := monotoneConjugateERealNonneg_mono (g := g)
    have hle : monotoneConjugateERealNonneg g (0 : EReal) ≤
        monotoneConjugateERealNonneg g (s : EReal) := hmon (by exact_mod_cast hs0)
    exact hle.trans hs.2
  have hterm_le :
      ∀ t : EReal, 0 ≤ t → t * (rα : EReal) - g t ≤ (αr : EReal) := by
    intro t ht
    by_cases ht_top : t = ⊤
    · simp [ht_top, hg_top]
    by_cases ht0 : t = 0
    · rcases hA_nonempty with ⟨s0, hs0⟩
      have hterm0 :
          t * (s0 : EReal) - g t ≤ monotoneConjugateERealNonneg g (s0 : EReal) :=
        term_le_monotoneConjugateERealNonneg (g := g) (s := (s0 : EReal)) (t := t) ht
      have hle0 : t * (s0 : EReal) - g t ≤ (αr : EReal) := hterm0.trans hs0.2
      simpa [ht0] using hle0
    have ht_bot : t ≠ (⊥ : EReal) := by
      intro ht_bot
      have ht' := ht
      simp [ht_bot] at ht'
    have ht_pos : (0 : EReal) < t := lt_of_le_of_ne ht (Ne.symm ht0)
    have hgt_bot : g t ≠ (⊥ : EReal) := by
      intro hgt_bot
      have hterm_top : (⊤ : EReal) ≤ monotoneConjugateERealNonneg g (0 : EReal) := by
        have hmem : (⊤ : EReal) ∈
            (fun t : EReal => t * (0 : EReal) - g t) '' {t : EReal | 0 ≤ t} := by
          refine ⟨t, ht, ?_⟩
          simp [hgt_bot]
        exact le_sSup hmem
      have : (⊤ : EReal) ≤ (αr : EReal) := hterm_top.trans hA0
      exact (not_top_le_coe αr) this
    by_cases hgtop : g t = ⊤
    · simp [hgtop]
    set r : ℝ := t.toReal
    set z : ℝ := (g t).toReal
    have ht_eq : (r : EReal) = t := by
      simpa [r] using (EReal.coe_toReal (x := t) ht_top ht_bot)
    have hz_eq : (z : EReal) = g t := by
      simpa [z] using (EReal.coe_toReal (x := g t) hgtop hgt_bot)
    have hr_nonneg : 0 ≤ r := by
      have : (0 : EReal) ≤ (r : EReal) := by simpa [ht_eq] using ht
      exact (EReal.coe_le_coe_iff).1 this
    have hr_ne : r ≠ 0 := by
      intro hr0
      have : (t : EReal) = (0 : EReal) := by
        have : (r : EReal) = (0 : EReal) := by simp [hr0]
        simpa [ht_eq] using this
      exact ht0 (by simpa using this)
    have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (by symm; exact hr_ne)
    have hr_le : rα ≤ (αr + z) / r := by
      refine csSup_le hA_nonempty ?_
      intro s hs
      have hterm :
          t * (s : EReal) - g t ≤ (αr : EReal) :=
        (term_le_monotoneConjugateERealNonneg (g := g) (s := (s : EReal)) (t := t) ht).trans hs.2
      have hle' : r * s - z ≤ αr := by
        have hle'' : ((r * s - z) : EReal) ≤ (αr : EReal) := by
          simpa [ht_eq, hz_eq] using hterm
        exact (EReal.coe_le_coe_iff).1 hle''
      have hineq : s * r ≤ αr + z := by
        nlinarith
      have hbound : s ≤ (αr + z) / r := by
        exact (le_div_iff₀ hr_pos).2 hineq
      exact hbound
    have hineq : r * rα ≤ αr + z := by
      have h := (le_div_iff₀ hr_pos).1 hr_le
      simpa [mul_comm] using h
    have hle'' : ((r * rα - z) : EReal) ≤ (αr : EReal) := by
      exact_mod_cast (by nlinarith)
    have hle : t * (rα : EReal) - g t ≤ (αr : EReal) := by
      simpa [ht_eq, hz_eq, mul_comm] using hle''
    exact hle
  have hsup :
      monotoneConjugateERealNonneg g ((rα : ℝ) : EReal) ≤ (αr : EReal) := by
    unfold monotoneConjugateERealNonneg
    refine sSup_le ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hterm_le t ht
  exact ⟨hr_nonneg, by simpa [A, rα] using hsup⟩

/-- If `g ⊤ = ⊤` and `g` is finite at some positive real point, a bounded nonempty
real sublevel of the monotone conjugate on the nonnegative ray extends to the closed
interval from zero to its real supremum. -/
lemma monotoneConjugateERealNonneg_le_iff_le_csSup {g : EReal → EReal} (hg_top : g ⊤ = ⊤)
    (hζ : ∃ ζ : ℝ, 0 < ζ ∧ g (ζ : EReal) ≠ ⊤ ∧ g (ζ : EReal) ≠ ⊥) {αr : ℝ}
    (hA_bdd : BddAbove
      {s : ℝ | 0 ≤ s ∧ monotoneConjugateERealNonneg g (s : EReal) ≤ (αr : EReal)})
    (hA_nonempty :
      ({s : ℝ | 0 ≤ s ∧ monotoneConjugateERealNonneg g (s : EReal) ≤ (αr : EReal)}).Nonempty)
    {s : EReal} (hs : 0 ≤ s) :
    monotoneConjugateERealNonneg g s ≤ (αr : EReal) ↔
      s ≤ ((sSup {r : ℝ | 0 ≤ r ∧
        monotoneConjugateERealNonneg g (r : EReal) ≤ (αr : EReal)} : ℝ) : EReal) := by
  constructor
  · intro hsub
    have hne_top : s ≠ ⊤ := by
      intro htop
      rw [htop, monotoneConjugateERealNonneg_top_of_exists_finite hζ] at hsub
      exact not_top_le_coe αr hsub
    have hne_bot : s ≠ ⊥ := ne_of_gt (EReal.bot_lt_zero.trans_le hs)
    have hcoe : (s.toReal : EReal) = s := EReal.coe_toReal hne_top hne_bot
    have hmem : s.toReal ∈
        {r : ℝ | 0 ≤ r ∧ monotoneConjugateERealNonneg g (r : EReal) ≤ (αr : EReal)} := by
      refine ⟨EReal.coe_le_coe_iff.mp ?_, ?_⟩
      · simpa only [hcoe, EReal.coe_zero] using hs
      · simpa only [hcoe] using hsub
    exact hcoe.ge.trans (EReal.coe_le_coe_iff.mpr (le_csSup hA_bdd hmem))
  · intro hcutoff
    exact (monotoneConjugateERealNonneg_mono hcutoff).trans
      (csSup_cutoff_mem_sublevel_monotoneConjugateERealNonneg hg_top hA_bdd hA_nonempty).2

/-- A convex interpolation bound for the monotone conjugate on the nonnegative ray. -/
lemma monotoneConjugateERealNonneg_le_affine {g : EReal → EReal} (hg_top : g ⊤ = ⊤)
    (h0_ne_top : monotoneConjugateERealNonneg g (0 : EReal) ≠ ⊤) {s0 lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam1 : lam ≤ 1) :
    monotoneConjugateERealNonneg g ((lam * s0 : ℝ) : EReal) ≤
      ((1 - lam : ℝ) : EReal) * monotoneConjugateERealNonneg g (0 : EReal) +
        ((lam : ℝ) : EReal) * monotoneConjugateERealNonneg g (s0 : EReal) := by
  classical
  unfold monotoneConjugateERealNonneg
  refine sSup_le ?_
  rintro _ ⟨t, ht, rfl⟩
  by_cases ht_top : t = ⊤
  · simp [ht_top, hg_top]
  have ht_bot : t ≠ (⊥ : EReal) := by
    intro ht_bot
    have ht' := ht
    simp [ht_bot] at ht'
  have hgt_bot : g t ≠ (⊥ : EReal) := by
    intro hgt_bot
    have hmem :
        (⊤ : EReal) ∈
          (fun u : EReal => u * (0 : EReal) - g u) '' {u : EReal | 0 ≤ u} := by
      refine ⟨t, ht, ?_⟩
      simp [hgt_bot]
    have htop :
        monotoneConjugateERealNonneg g (0 : EReal) = ⊤ := by
      apply le_antisymm le_top
      simpa [monotoneConjugateERealNonneg] using (le_sSup hmem)
    exact h0_ne_top htop
  by_cases hgt_top : g t = ⊤
  · simp [hgt_top]
  set r : ℝ := t.toReal
  set z : ℝ := (g t).toReal
  have ht_eq : (r : EReal) = t := by
    simpa [r] using (EReal.coe_toReal (x := t) ht_top ht_bot)
  have hz_eq : (z : EReal) = g t := by
    simpa [z] using (EReal.coe_toReal (x := g t) hgt_top hgt_bot)
  have hterm0 :
      t * (0 : EReal) - g t ≤ monotoneConjugateERealNonneg g (0 : EReal) :=
    term_le_monotoneConjugateERealNonneg (g := g) (s := (0 : EReal)) (t := t) ht
  have hterm1 :
      t * (s0 : EReal) - g t ≤ monotoneConjugateERealNonneg g (s0 : EReal) :=
    term_le_monotoneConjugateERealNonneg (g := g) (s := (s0 : EReal)) (t := t) ht
  have hterm0' :
      ((r * 0 - z : ℝ) : EReal) ≤ monotoneConjugateERealNonneg g (0 : EReal) := by
    simpa [ht_eq, hz_eq, EReal.coe_mul, EReal.coe_sub] using hterm0
  have hterm1' :
      ((r * s0 - z : ℝ) : EReal) ≤ monotoneConjugateERealNonneg g (s0 : EReal) := by
    simpa [ht_eq, hz_eq, EReal.coe_mul, EReal.coe_sub] using hterm1
  have hlam0' : (0 : EReal) ≤ ((1 - lam : ℝ) : EReal) := by
    exact_mod_cast (sub_nonneg.mpr hlam1)
  have hlam1' : (0 : EReal) ≤ ((lam : ℝ) : EReal) := by
    exact_mod_cast hlam0
  have hmul0 :
      ((1 - lam : ℝ) : EReal) * ((r * 0 - z : ℝ) : EReal) ≤
        ((1 - lam : ℝ) : EReal) * monotoneConjugateERealNonneg g (0 : EReal) :=
    mul_le_mul_of_nonneg_left hterm0' hlam0'
  have hmul1 :
      ((lam : ℝ) : EReal) * ((r * s0 - z : ℝ) : EReal) ≤
        ((lam : ℝ) : EReal) * monotoneConjugateERealNonneg g (s0 : EReal) :=
    mul_le_mul_of_nonneg_left hterm1' hlam1'
  have hsum :
      ((1 - lam : ℝ) : EReal) * ((r * 0 - z : ℝ) : EReal) +
          ((lam : ℝ) : EReal) * ((r * s0 - z : ℝ) : EReal) ≤
        ((1 - lam : ℝ) : EReal) * monotoneConjugateERealNonneg g (0 : EReal) +
          ((lam : ℝ) : EReal) * monotoneConjugateERealNonneg g (s0 : EReal) :=
    add_le_add hmul0 hmul1
  have hreal :
      r * (lam * s0) - z = (1 - lam) * (r * 0 - z) + lam * (r * s0 - z) := by
    ring
  have hlin :
      (r : EReal) * ((lam * s0 : ℝ) : EReal) - (z : EReal) =
        ((1 - lam : ℝ) : EReal) * ((r * 0 - z : ℝ) : EReal) +
          ((lam : ℝ) : EReal) * ((r * s0 - z : ℝ) : EReal) := by
    calc
      (r : EReal) * ((lam * s0 : ℝ) : EReal) - (z : EReal) =
          ((r * (lam * s0) - z : ℝ) : EReal) := by
        simp [EReal.coe_mul, mul_comm]
      _ = (( (1 - lam) * (r * 0 - z) + lam * (r * s0 - z) : ℝ) : EReal) := by
        simp [hreal]
      _ =
          ((1 - lam : ℝ) : EReal) * ((r * 0 - z : ℝ) : EReal) +
            ((lam : ℝ) : EReal) * ((r * s0 - z : ℝ) : EReal) := by
        rw [EReal.coe_add, EReal.coe_mul, EReal.coe_mul]
  have hlin' :
      t * ((lam * s0 : ℝ) : EReal) - g t =
        ((1 - lam : ℝ) : EReal) * ((r * 0 - z : ℝ) : EReal) +
          ((lam : ℝ) : EReal) * ((r * s0 - z : ℝ) : EReal) := by
    simpa [ht_eq, hz_eq] using hlin
  have hlin'' :
      t * ((lam * s0 : ℝ) : EReal) - g t =
        ((1 - lam : ℝ) : EReal) * ((-z : ℝ) : EReal) +
          ((lam : ℝ) : EReal) * ((r * s0 - z : ℝ) : EReal) := by
    simpa [mul_zero, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hlin'
  have hsum' :
      ((1 - lam : ℝ) : EReal) * ((-z : ℝ) : EReal) +
          ((lam : ℝ) : EReal) * ((r * s0 - z : ℝ) : EReal) ≤
        ((1 - lam : ℝ) : EReal) * monotoneConjugateERealNonneg g (0 : EReal) +
          ((lam : ℝ) : EReal) * monotoneConjugateERealNonneg g (s0 : EReal) := by
    simpa [mul_zero, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hsum
  calc
    t * ((lam * s0 : ℝ) : EReal) - g t =
        ((1 - lam : ℝ) : EReal) * ((-z : ℝ) : EReal) +
          ((lam : ℝ) : EReal) * ((r * s0 - z : ℝ) : EReal) := hlin''
    _ ≤ ((1 - lam : ℝ) : EReal) * monotoneConjugateERealNonneg g (0 : EReal) +
          ((lam : ℝ) : EReal) * monotoneConjugateERealNonneg g (s0 : EReal) := hsum'

/-- Cutoffs for the monotone conjugate are either both zero or both positive. -/
lemma cutoff_pos_or_all_zero_of_monotoneConjugateERealNonneg {g : EReal → EReal} (hg_top : g ⊤ = ⊤)
    (h0_ne_bot : monotoneConjugateERealNonneg g (0 : EReal) ≠ ⊥) {αr βr : ℝ}
    (hα0 : monotoneConjugateERealNonneg g (0 : EReal) < (αr : EReal))
    (hβ0 : monotoneConjugateERealNonneg g (0 : EReal) < (βr : EReal))
    (hAα_bdd : BddAbove
      {s : ℝ | 0 ≤ s ∧ monotoneConjugateERealNonneg g (s : EReal) ≤ (αr : EReal)})
    (hAβ_bdd : BddAbove
      {s : ℝ | 0 ≤ s ∧ monotoneConjugateERealNonneg g (s : EReal) ≤ (βr : EReal)}) :
    (sSup {s : ℝ | 0 ≤ s ∧ monotoneConjugateERealNonneg g (s : EReal) ≤ (αr : EReal)} = 0 ∧
        sSup {s : ℝ | 0 ≤ s ∧ monotoneConjugateERealNonneg g (s : EReal) ≤ (βr : EReal)} = 0) ∨
      (0 <
          sSup {s : ℝ | 0 ≤ s ∧ monotoneConjugateERealNonneg g (s : EReal) ≤ (αr : EReal)} ∧
        0 <
          sSup {s : ℝ | 0 ≤ s ∧ monotoneConjugateERealNonneg g (s : EReal) ≤ (βr : EReal)}) := by
  classical
  let gPlus : EReal → EReal := monotoneConjugateERealNonneg g
  let Aα : Set ℝ := {s : ℝ | 0 ≤ s ∧ gPlus (s : EReal) ≤ (αr : EReal)}
  let Aβ : Set ℝ := {s : ℝ | 0 ≤ s ∧ gPlus (s : EReal) ≤ (βr : EReal)}
  let rα : ℝ := sSup Aα
  let rβ : ℝ := sSup Aβ
  by_cases hdeg : ∀ s : ℝ, 0 < s → gPlus (s : EReal) = ⊤
  · have hAα_nonempty : Aα.Nonempty := by
      refine ⟨0, ?_⟩
      refine ⟨by exact le_rfl, ?_⟩
      exact le_of_lt (by simpa [gPlus] using hα0)
    have hAβ_nonempty : Aβ.Nonempty := by
      refine ⟨0, ?_⟩
      refine ⟨by exact le_rfl, ?_⟩
      exact le_of_lt (by simpa [gPlus] using hβ0)
    have hrα_le : rα ≤ 0 := by
      refine csSup_le hAα_nonempty ?_
      intro s hs
      by_contra hs0
      have hspos : 0 < s := lt_of_not_ge hs0
      have htop : gPlus (s : EReal) = ⊤ := hdeg s hspos
      have : (⊤ : EReal) ≤ (αr : EReal) := by simpa [htop] using hs.2
      exact (not_top_le_coe αr) this
    have hrβ_le : rβ ≤ 0 := by
      refine csSup_le hAβ_nonempty ?_
      intro s hs
      by_contra hs0
      have hspos : 0 < s := lt_of_not_ge hs0
      have htop : gPlus (s : EReal) = ⊤ := hdeg s hspos
      have : (⊤ : EReal) ≤ (βr : EReal) := by simpa [htop] using hs.2
      exact (not_top_le_coe βr) this
    have hrα_nonneg : 0 ≤ rα := by
      rcases hAα_nonempty with ⟨s, hs⟩
      have hs_le : s ≤ rα := le_csSup hAα_bdd (by simpa [Aα] using hs)
      exact le_trans hs.1 hs_le
    have hrβ_nonneg : 0 ≤ rβ := by
      rcases hAβ_nonempty with ⟨s, hs⟩
      have hs_le : s ≤ rβ := le_csSup hAβ_bdd (by simpa [Aβ] using hs)
      exact le_trans hs.1 hs_le
    exact Or.inl ⟨le_antisymm hrα_le hrα_nonneg, le_antisymm hrβ_le hrβ_nonneg⟩
  · have h0_ne_top : gPlus (0 : EReal) ≠ ⊤ := by
      intro h0top
      have hα0' := hα0
      simp [gPlus, h0top] at hα0'
    have hmon := monotoneConjugateERealNonneg_mono (g := g)
    obtain ⟨s0, hs0pos, hs0top⟩ : ∃ s0 : ℝ, 0 < s0 ∧ gPlus (s0 : EReal) ≠ ⊤ := by
      by_contra hnone
      apply hdeg
      intro s hs
      by_contra hne
      exact hnone ⟨s, hs, hne⟩
    have hs0bot : gPlus (s0 : EReal) ≠ (⊥ : EReal) := by
      intro hs0bot
      have hle : gPlus (0 : EReal) ≤ gPlus (s0 : EReal) :=
        hmon (by exact_mod_cast (le_of_lt hs0pos))
      have : gPlus (0 : EReal) = (⊥ : EReal) := le_bot_iff.mp (by simpa [hs0bot] using hle)
      exact h0_ne_bot this
    set r0 : ℝ := (gPlus (0 : EReal)).toReal
    set r1 : ℝ := (gPlus (s0 : EReal)).toReal
    have h0coe : (r0 : EReal) = gPlus (0 : EReal) := by
      simpa [r0] using (EReal.coe_toReal (x := gPlus (0 : EReal)) h0_ne_top h0_ne_bot)
    have h1coe : (r1 : EReal) = gPlus (s0 : EReal) := by
      simpa [r1] using (EReal.coe_toReal (x := gPlus (s0 : EReal)) hs0top hs0bot)
    have hr0_lt : r0 < αr := by
      have : (r0 : EReal) < (αr : EReal) := by simpa [h0coe] using hα0
      exact (EReal.coe_lt_coe_iff).1 this
    have hr0_lt' : r0 < βr := by
      have : (r0 : EReal) < (βr : EReal) := by simpa [h0coe] using hβ0
      exact (EReal.coe_lt_coe_iff).1 this
    by_cases hEq : r1 = r0
    · have hsα : gPlus ((s0 / 2 : ℝ) : EReal) ≤ (αr : EReal) := by
        have hle : gPlus ((s0 / 2 : ℝ) : EReal) ≤ gPlus (s0 : EReal) :=
          hmon (by exact_mod_cast (by linarith [hs0pos]))
        have hle' : gPlus (s0 : EReal) ≤ (αr : EReal) := by
          have hlt : (r1 : EReal) < (αr : EReal) := by
            simpa [h1coe, h0coe, hEq] using hα0
          have hle : (r1 : EReal) ≤ (αr : EReal) := le_of_lt hlt
          simpa [h1coe] using hle
        exact hle.trans hle'
      have hsβ : gPlus ((s0 / 2 : ℝ) : EReal) ≤ (βr : EReal) := by
        have hle : gPlus ((s0 / 2 : ℝ) : EReal) ≤ gPlus (s0 : EReal) :=
          hmon (by exact_mod_cast (by linarith [hs0pos]))
        have hle' : gPlus (s0 : EReal) ≤ (βr : EReal) := by
          have hlt : (r1 : EReal) < (βr : EReal) := by
            simpa [h1coe, h0coe, hEq] using hβ0
          have hle : (r1 : EReal) ≤ (βr : EReal) := le_of_lt hlt
          simpa [h1coe] using hle
        exact hle.trans hle'
      have hAα_pos : 0 < rα := by
        have hs_mem : (s0 / 2) ∈ Aα := by
          refine ⟨by linarith [hs0pos], ?_⟩
          simpa [Aα, gPlus] using hsα
        have hs_le : s0 / 2 ≤ rα := le_csSup hAα_bdd (by simpa [Aα] using hs_mem)
        exact lt_of_lt_of_le (by linarith [hs0pos]) hs_le
      have hAβ_pos : 0 < rβ := by
        have hs_mem : (s0 / 2) ∈ Aβ := by
          refine ⟨by linarith [hs0pos], ?_⟩
          simpa [Aβ, gPlus] using hsβ
        have hs_le : s0 / 2 ≤ rβ := le_csSup hAβ_bdd (by simpa [Aβ] using hs_mem)
        exact lt_of_lt_of_le (by linarith [hs0pos]) hs_le
      exact Or.inr ⟨hAα_pos, hAβ_pos⟩
    · have hgt : r0 < r1 := by
        have hle : (r0 : EReal) ≤ (r1 : EReal) := by
          have hle' : gPlus (0 : EReal) ≤ gPlus (s0 : EReal) :=
            hmon (by exact_mod_cast (le_of_lt hs0pos))
          simpa [h0coe, h1coe] using hle'
        have hle' : r0 ≤ r1 := (EReal.coe_le_coe_iff).1 hle
        exact lt_of_le_of_ne hle' (Ne.symm hEq)
      have hpos_of_level :
          ∀ γr : ℝ, gPlus (0 : EReal) < (γr : EReal) →
            ∃ s : ℝ, 0 < s ∧ gPlus (s : EReal) ≤ (γr : EReal) := by
        intro γr hγ0
        have hr0_ltγ : r0 < γr := by
          have : (r0 : EReal) < (γr : EReal) := by simpa [h0coe] using hγ0
          exact (EReal.coe_lt_coe_iff).1 this
        set lam : ℝ := min 1 ((γr - r0) / (2 * (r1 - r0)))
        have hlampos : 0 < lam := by
          have hpos1 : 0 < (1 : ℝ) := by linarith
          have hpos2 : 0 < (γr - r0) / (2 * (r1 - r0)) := by
            have hnum : 0 < γr - r0 := by linarith [hr0_ltγ]
            have hden : 0 < 2 * (r1 - r0) := by linarith [hgt]
            exact div_pos hnum hden
          exact lt_min_iff.mpr ⟨hpos1, hpos2⟩
        have hlam1 : lam ≤ 1 := by
          exact min_le_left _ _
        have hlam0 : 0 ≤ lam := le_of_lt hlampos
        have hconv :
            gPlus ((lam * s0 : ℝ) : EReal) ≤
              ((1 - lam : ℝ) : EReal) * gPlus (0 : EReal) +
                ((lam : ℝ) : EReal) * gPlus (s0 : EReal) := by
          simpa [gPlus] using
            (monotoneConjugateERealNonneg_le_affine (g := g) hg_top h0_ne_top (s0 := s0)
              (lam := lam) hlam0 hlam1)
        have hconv' :
            gPlus ((lam * s0 : ℝ) : EReal) ≤
              (((1 - lam) * r0 + lam * r1 : ℝ) : EReal) := by
          rw [EReal.coe_add, EReal.coe_mul (1 - lam) r0, EReal.coe_mul lam r1, h0coe, h1coe]
          exact hconv
        have hlamle :
            lam * (r1 - r0) ≤ (γr - r0) / 2 := by
          have hlamle' : lam ≤ (γr - r0) / (2 * (r1 - r0)) := by
            exact min_le_right _ _
          have hden : 0 < r1 - r0 := by linarith [hgt]
          have hmul := (mul_le_mul_of_nonneg_right hlamle' (le_of_lt hden))
          have : (γr - r0) / (2 * (r1 - r0)) * (r1 - r0) = (γr - r0) / 2 := by
            field_simp [ne_of_gt hden]
          simpa [this, mul_comm, mul_left_comm, mul_assoc] using hmul
        have hreal : (1 - lam) * r0 + lam * r1 ≤ γr := by
          have hcalc : r0 + lam * (r1 - r0) ≤ r0 + (γr - r0) / 2 := by
            nlinarith [hlamle]
          have hlt : r0 + (γr - r0) / 2 < γr := by linarith
          have hrewrite : (1 - lam) * r0 + lam * r1 = r0 + lam * (r1 - r0) := by
            ring
          nlinarith [hcalc, hlt, hrewrite]
        have hle : gPlus ((lam * s0 : ℝ) : EReal) ≤ (γr : EReal) :=
          hconv'.trans (by exact_mod_cast hreal)
        exact ⟨lam * s0, by nlinarith [hs0pos, hlampos], hle⟩
      obtain ⟨sα, hsαpos, hsαle⟩ := hpos_of_level αr (by simpa [gPlus] using hα0)
      obtain ⟨sβ, hsβpos, hsβle⟩ := hpos_of_level βr (by simpa [gPlus] using hβ0)
      have hAα_pos : 0 < rα := by
        have hs_mem : sα ∈ Aα := by
          refine ⟨le_of_lt hsαpos, ?_⟩
          simpa [Aα, gPlus] using hsαle
        have hs_le : sα ≤ rα := le_csSup hAα_bdd (by simpa [Aα] using hs_mem)
        exact lt_of_lt_of_le hsαpos hs_le
      have hAβ_pos : 0 < rβ := by
        have hs_mem : sβ ∈ Aβ := by
          refine ⟨le_of_lt hsβpos, ?_⟩
          simpa [Aβ, gPlus] using hsβle
        have hs_le : sβ ≤ rβ := le_csSup hAβ_bdd (by simpa [Aβ] using hs_mem)
        exact lt_of_lt_of_le hsβpos hs_le
      exact Or.inr ⟨hAα_pos, hAβ_pos⟩
