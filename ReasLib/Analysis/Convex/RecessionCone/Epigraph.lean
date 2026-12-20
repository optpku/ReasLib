/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Qiming Dai, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.RecessionCone.Basic
public import ReasLib.Data.EReal.Function
public import ReasLib.Analysis.Convex.ExtendedIndicator
public import ReasLib.Analysis.Convex.ProperFunctionOn
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import ReasLib.Analysis.Real.FiniteSum
import ReasLib.Data.EReal.FiniteSum

/-!
# Recession cones of real-height epigraphs

When the component functions avoid `⊥`, have convex real-height epigraphs, and
their epigraph recession cones are represented by bottom-free functions, the
recession cone of a finite separable sum epigraph is represented by the sum of
those functions. For the extended indicator of a nonempty set, the recession
cone is the epigraph of the indicator of the set's recession cone. A proper
convex function's epigraph admits only nonnegative vertical recession directions.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 9.
-/

public section

/-- A direction outside the real-height epigraph recession cone has an epigraph point
whose translate at some nonnegative time violates the epigraph bound. -/
lemma Set.exists_realEpigraph_violation_of_not_mem_rayRecessionCone {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → EReal} {v : E} {a : Real}
    (hnot :
      (v, a) ∉ Set.rayRecessionCone ℝ (realEpigraph f)) :
    ∃ x μ t,
      0 ≤ t ∧
        f (x + t • v) > ((μ + t * a : Real) : EReal) ∧
          f x ≤ (μ : EReal) := by
  classical
  have hnot' :
      ¬ (∀ x ∈ realEpigraph f, ∀ t : Real, 0 ≤ t →
        x + t • (v, a) ∈ realEpigraph f) := fun h => hnot (Set.mem_rayRecessionCone_iff.mpr h)
  push Not at hnot'
  rcases hnot' with ⟨x, hx, t, ht, hnotmem⟩
  rcases x with ⟨x, μ⟩
  have hxle : f x ≤ (μ : EReal) :=
    mem_realEpigraph.mp hx
  have hnotmem' :
      (x + t • v, μ + t * a) ∉ realEpigraph f := by
    simpa using hnotmem
  have hnotle : ¬ f (x + t • v) ≤ ((μ + t * a : Real) : EReal) := by
    intro hle
    exact hnotmem' (mem_realEpigraph.mpr hle)
  refine ⟨x, μ, t, ht, ?_, hxle⟩
  exact lt_of_not_ge hnotle

/-- If each ray recession cone equals the real-height epigraph of a function that avoids
bottom, each original epigraph is nonempty. -/
lemma Set.realEpigraph_nonempty_of_rayRecessionCone_eq {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    {f f0_plus : ι → E → EReal}
    (hnotbot0 : ∀ i : ι, ∀ x, f0_plus i x ≠ (⊥ : EReal))
    (hrec_i :
      ∀ i : ι,
        Set.rayRecessionCone ℝ (realEpigraph (f i)) =
          realEpigraph (f0_plus i)) :
    ∀ i : ι, Set.Nonempty (realEpigraph (f i)) := by
  intro i
  by_contra hne
  have hempty :
      realEpigraph (f i) = ∅ :=
    (Set.not_nonempty_iff_eq_empty).1 hne
  have hrec_univ :
      Set.rayRecessionCone ℝ (realEpigraph (f i)) =
        (Set.univ : Set (E × Real)) := by
    ext p
    simp [Set.mem_rayRecessionCone_iff, hempty]
  have hEpi_univ :
      realEpigraph (f0_plus i) =
        (Set.univ : Set (E × Real)) := by
    simpa [hrec_univ] using (hrec_i i).symm
  have hbot : f0_plus i (0 : E) = (⊥ : EReal) := by
    have hlt : ∀ y : Real, f0_plus i (0 : E) < (y : EReal) := by
      intro y
      have hle :
          f0_plus i (0 : E) ≤ ((y - 1 : ℝ) : EReal) := by
        have hmem :
            ((0 : E), (y - 1)) ∈
              realEpigraph (f0_plus i) := by
          simp [hEpi_univ]
        exact mem_realEpigraph.mp hmem
      have hlt' : ((y - 1 : Real) : EReal) < (y : EReal) := by
        exact (EReal.coe_lt_coe_iff).2 (by linarith)
      exact lt_of_le_of_lt hle hlt'
    exact (EReal.eq_bot_iff_forall_lt _).2 hlt
  exact (hnotbot0 i (0 : E)) hbot

/-- For a convex epigraph and a slope strictly below its recession value, there is an
epigraph point whose translate at the given positive time attains the slope bound up to
the prescribed positive slack. -/
lemma Set.exists_realEpigraph_approx_at_step {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f f0_plus : E → EReal}
    (hrec :
      Set.rayRecessionCone ℝ (realEpigraph f) =
        realEpigraph f0_plus)
    (hconv : Convex Real (realEpigraph f))
    {v : E} {a : Real} (ha : ((a : Real) : EReal) < f0_plus v)
    {t : Real} (ht : 0 < t) {ε : Real} (hε : 0 < ε) :
    ∃ x : E, ∃ μ : Real, f x ≤ (μ : EReal) ∧
      ((μ + t * a - ε : Real) : EReal) ≤ f (x + t • v) := by
  classical
  set a' : Real := a - ε / t
  have hlt_a' : a' < a := by
    have hεt : 0 < ε / t := by
      exact div_pos hε ht
    dsimp [a']
    linarith
  have hlt_a'ereal : ((a' : Real) : EReal) < (a : EReal) :=
    (EReal.coe_lt_coe_iff).2 hlt_a'
  have ha' : ((a' : Real) : EReal) < f0_plus v := lt_trans hlt_a'ereal ha
  have hnot_mem :
      (v, a') ∉ Set.rayRecessionCone ℝ (realEpigraph f) := by
    intro hmem
    have hmem' :
        (v, a') ∈ realEpigraph f0_plus := by
      simpa [hrec] using hmem
    have hle :
        f0_plus v ≤ (a' : EReal) :=
      mem_realEpigraph.mp hmem'
    exact (not_lt_of_ge hle) ha'
  have hnot_all :
      ¬ ∀ x ∈ realEpigraph f,
        x + t • (v, a') ∈ realEpigraph f := by
    intro hforall
    have hmem :
        (v, a') ∈ Set.rayRecessionCone ℝ (realEpigraph f) := by
      exact
        mem_recessionCone_of_add_mem_fixed_t
          (C := realEpigraph f) hconv (v := (v, a')) (t := t) ht
          hforall
    exact hnot_mem hmem
  push Not at hnot_all
  rcases hnot_all with ⟨x, hx, hnotmem⟩
  rcases x with ⟨x, μ⟩
  have hxle : f x ≤ (μ : EReal) :=
    mem_realEpigraph.mp hx
  have hnotmem' :
      (x + t • v, μ + t * a') ∉ realEpigraph f := by
    exact hnotmem
  have hnotle : ¬ f (x + t • v) ≤ ((μ + t * a' : Real) : EReal) := by
    intro hle
    exact hnotmem' (mem_realEpigraph.mpr hle)
  have hlt : f (x + t • v) > ((μ + t * a' : Real) : EReal) :=
    lt_of_not_ge hnotle
  have hcalc' : t * a' = t * a - ε := by
    dsimp [a']
    calc
      t * (a - ε / t) = t * a - t * (ε / t) := by ring
      _ = t * a - ε := by
        have hmul : t * (ε / t) = ε := by
          field_simp [ne_of_gt ht]
        simp [hmul]
  have hcalc : μ + t * a - ε = μ + t * a' := by
    linarith [hcalc']
  refine ⟨x, μ, hxle, ?_⟩
  have hle : ((μ + t * a' : Real) : EReal) ≤ f (x + t • v) := le_of_lt hlt
  simpa [hcalc] using hle

open scoped BigOperators

/-- If all translated summands are finite, a strict violation at one index exceeding
the total slack at the others contradicts the upper bound on the translated sum. -/
private lemma finite_sum_epigraph_contradiction {E : Type*} [AddCommGroup E] [Module ℝ E] {m : Nat}
    {f f0_plus : Fin m → E → EReal}
    {g : (Fin m → E) → EReal}
    (hg : g = fun x => Finset.univ.sum (fun i => f i (x i)))
    (hnotbot : ∀ i : Fin m, ∀ x, f i x ≠ (⊥ : EReal))
    (_hnotbot0 : ∀ i : Fin m, ∀ x, f0_plus i x ≠ (⊥ : EReal))
    (_hrec_i :
      ∀ i : Fin m,
        Set.rayRecessionCone ℝ (realEpigraph (f i)) =
          realEpigraph (f0_plus i))
    {p : (Fin m → E) × Real} {i0 : Fin m} {a : Fin m → Real}
    {x0 : E} {μ0 t : Real}
    (hgt0 : f i0 (x0 + t • p.1 i0) > ((μ0 + t * a i0 : Real) : EReal))
    (_hx0 : f i0 x0 ≤ (μ0 : EReal))
    (ha_sum : Finset.univ.sum (fun i => a i) = p.2)
    {x : Fin m → E} {μ : Fin m → Real}
    (hxi0 : x i0 = x0) (hμi0 : μ i0 = μ0)
    (_hxle : ∀ i, f i (x i) ≤ (μ i : EReal))
    {ε : Fin m → Real}
    (hslack :
      ∀ i ≠ i0,
        ((μ i + t * a i - ε i : Real) : EReal) ≤ f i (x i + t • p.1 i))
    (hε :
      (Finset.univ.erase i0).sum (fun i => ε i) <
        (f i0 (x0 + t • p.1 i0)).toReal - (μ0 + t * a i0))
    (hmem''' :
      g (x + t • p.1) ≤ (Finset.univ.sum (fun i => μ i) + t * p.2 : EReal))
    (htopg : ¬ ∃ i, f i (x i + t • p.1 i) = (⊤ : EReal)) :
    False := by
  classical
  let β : Fin m → EReal := fun i => f i (x i + t • p.1 i)
  let b : Fin m → Real := fun i => μ i + t * a i
  have hnot_top : ∀ i, β i ≠ (⊤ : EReal) := by
    intro i htopi
    exact htopg ⟨i, by simpa [β] using htopi⟩
  have hnot_bot : ∀ i, β i ≠ (⊥ : EReal) := by
    intro i
    exact hnotbot i (x i + t • p.1 i)
  have hgt : β i0 > (b i0 : EReal) := by
    simpa [β, b, hxi0, hμi0] using hgt0
  have hslack' : ∀ i ≠ i0, β i ≥ ((b i - ε i : Real) : EReal) := by
    intro i hi
    have h := hslack i hi
    simpa [β, b, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h
  have hε' :
      (Finset.univ.erase i0).sum (fun i => ε i) <
        (β i0).toReal - b i0 := by
    simpa [β, b, hxi0, hμi0] using hε
  have hsum_gt :
      Finset.univ.sum (fun i => β i) > (Finset.univ.sum (fun i => b i) : EReal) :=
    EReal.coe_sum_lt_sum_of_slack_lt_gap (β := β) (b := b) (ε := ε) (i0 := i0)
      hnot_top hnot_bot hgt hslack' hε'
  have hsum_le :
      Finset.univ.sum (fun i => β i) ≤ (Finset.univ.sum (fun i => b i) : EReal) := by
    have hsum_b : Finset.univ.sum b = Finset.univ.sum μ + t * p.2 := by
      simp only [b, Finset.sum_add_distrib, ← Finset.mul_sum, ha_sum]
    simp only [ereal_sum_coe, hsum_b]
    simpa only [hg, β, Pi.add_apply, Pi.smul_apply, ereal_sum_coe, ← EReal.coe_mul,
      ← EReal.coe_add] using hmem'''
  exact (not_lt_of_ge hsum_le) hsum_gt

/-- For a nonempty finite family of bottom-free functions, componentwise real-epigraph
recession directions give a recession direction for the separable sum, with heights added. -/
lemma Set.mem_rayRecessionCone_realEpigraph_sum_pi {E : Type*} [AddCommGroup E] [Module ℝ E]
    {m : Nat} {f : Fin m → E → EReal} (hm : 0 < m) {v : Fin m → E} {a : Fin m → ℝ}
    (hnotbot : ∀ i x, f i x ≠ ⊥)
    (hrec : ∀ i, (v i, a i) ∈ Set.rayRecessionCone ℝ (realEpigraph (f i))) :
    (v, ∑ i, a i) ∈ Set.rayRecessionCone ℝ (realEpigraph (fun x => ∑ i, f i (x i))) := by
  rw [Set.mem_rayRecessionCone_iff]
  intro x hx t ht
  have hxle : (∑ i, f i (x.1 i)) ≤ (x.2 : EReal) := hx
  obtain ⟨μ, hμle, hμsum⟩ :=
    EReal.exists_real_sum_eq_of_sum_le hm (fun i => hnotbot i (x.1 i)) hxle
  have hcomp (i : Fin m) :
      f i (x.1 i + t • v i) ≤ ((μ i + t * a i : ℝ) : EReal) :=
    Set.mem_rayRecessionCone_iff.mp (hrec i) (mem_realEpigraph.mpr (hμle i)) t ht
  have hsum_le :
      (∑ i, f i (x.1 i + t • v i)) ≤ ∑ i, ((μ i + t * a i : ℝ) : EReal) :=
    Finset.sum_le_sum fun i _ => hcomp i
  have hsum_real : (∑ i, (μ i + t * a i)) = x.2 + t * ∑ i, a i := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hμsum]
  change (∑ i, f i (x.1 i + t • v i)) ≤ ((x.2 + t * ∑ i, a i : ℝ) : EReal)
  simpa only [ereal_sum_coe, hsum_real] using hsum_le

/-- For a finite family of bottom-free functions with convex real-height epigraphs, if the
component recession cones are the real-height epigraphs of bottom-free functions, then
the recession cone of the separable sum epigraph is the epigraph of their separable sum. -/
lemma Set.rayRecessionCone_realEpigraph_sum_pi {E : Type*} [AddCommGroup E] [Module ℝ E] {m : Nat}
    {f f0_plus : Fin m → E → EReal}
    (hnotbot : ∀ i : Fin m, ∀ x, f i x ≠ (⊥ : EReal))
    (hnotbot0 : ∀ i : Fin m, ∀ x, f0_plus i x ≠ (⊥ : EReal))
    (hconv_i :
      ∀ i : Fin m,
        Convex Real (realEpigraph (f i)))
    (hrec_i :
      ∀ i : Fin m,
        Set.rayRecessionCone ℝ (realEpigraph (f i)) =
          realEpigraph (f0_plus i)) :
    Set.rayRecessionCone ℝ (realEpigraph (fun x : Fin m → E => ∑ i, f i (x i))) =
      realEpigraph (fun x : Fin m → E => ∑ i, f0_plus i (x i)) := by
  classical
  let g : (Fin m → E) → EReal := fun x => ∑ i, f i (x i)
  let g0_plus : (Fin m → E) → EReal := fun x => ∑ i, f0_plus i (x i)
  change Set.rayRecessionCone ℝ (realEpigraph g) = realEpigraph g0_plus
  ext p
  by_cases hm : m = 0
  · subst hm
    let zeroHeight : (Fin 0 → E) → EReal := fun _ => 0
    have hgoal :
        p ∈ Set.rayRecessionCone ℝ (realEpigraph zeroHeight) ↔
          p ∈ realEpigraph zeroHeight := by
      rw [Set.mem_rayRecessionCone_iff]
      constructor
      · intro hp
        have hmem := hp (x := (0, (0 : ℝ))) (by simp [zeroHeight]) 1 zero_le_one
        change (0 : EReal) ≤ (((0 : ℝ) + (1 : ℝ) * p.2 : ℝ) : EReal) at hmem
        change (0 : EReal) ≤ (p.2 : EReal)
        simpa only [zero_add, one_mul] using hmem
      · intro hp x hx t ht
        change (0 : EReal) ≤ (x.2 : EReal) at hx
        change (0 : EReal) ≤ (p.2 : EReal) at hp
        have hx' : (0 : ℝ) ≤ x.2 := EReal.coe_le_coe_iff.mp hx
        have hp' : (0 : ℝ) ≤ p.2 := EReal.coe_le_coe_iff.mp hp
        change (0 : EReal) ≤ ((x.2 + t * p.2 : ℝ) : EReal)
        exact EReal.coe_le_coe_iff.mpr (add_nonneg hx' (mul_nonneg ht hp'))
    have hg : g = zeroHeight := by
      funext x
      simp [g, zeroHeight]
    have hg0 : g0_plus = zeroHeight := by
      funext x
      simp [g0_plus, zeroHeight]
    simpa only [hg, hg0] using hgoal
  · have hm' : 0 < m := Nat.pos_of_ne_zero hm
    constructor
    · intro hp
      have hne_epi := Set.realEpigraph_nonempty_of_rayRecessionCone_eq hnotbot0 hrec_i
      have hbot : ∀ i, f0_plus i (p.1 i) ≠ (⊥ : EReal) := by
        intro i
        exact hnotbot0 i (p.1 i)
      by_contra hle
      have hgt :
          Finset.univ.sum (fun i => f0_plus i (p.1 i)) > (p.2 : EReal) := by
        change ¬ g0_plus p.1 ≤ (p.2 : EReal) at hle
        have hgt' : g0_plus p.1 > (p.2 : EReal) := lt_of_not_ge hle
        simpa [g0_plus] using hgt'
      by_cases htop : ∃ i, f0_plus i (p.1 i) = (⊤ : EReal)
      · rcases htop with ⟨i0, htop⟩
        classical
        let a' : Fin m → Real := fun i =>
          if i = i0 then 0 else (f0_plus i (p.1 i)).toReal - 1
        have ha'_lt : ∀ i ≠ i0, ((a' i : Real) : EReal) < f0_plus i (p.1 i) := by
          intro i hi
          by_cases htopi : f0_plus i (p.1 i) = (⊤ : EReal)
          · have : ((a' i : Real) : EReal) < (⊤ : EReal) := by
              exact EReal.coe_lt_top (a' i)
            simpa [a', hi, htopi] using this
          · have hboti : f0_plus i (p.1 i) ≠ (⊥ : EReal) := hnotbot0 i (p.1 i)
            have hβ_eq :
                f0_plus i (p.1 i) =
                  ((f0_plus i (p.1 i)).toReal : EReal) := by
              simpa using (EReal.coe_toReal htopi hboti).symm
            have hlt_real : a' i < (f0_plus i (p.1 i)).toReal := by
              simp [a', hi]
            have hlt' :
                ((a' i : Real) : EReal) <
                  ((f0_plus i (p.1 i)).toReal : EReal) :=
              (EReal.coe_lt_coe_iff).2 hlt_real
            rw [hβ_eq]
            exact hlt'
        let a : Fin m → Real := fun i =>
          if i = i0 then p.2 - (Finset.univ.erase i0).sum (fun j => a' j) else a' i
        have ha_sum : Finset.univ.sum (fun i => a i) = p.2 := by
          have hsum_a :
              Finset.univ.sum (fun i => a i) =
                a i0 + (Finset.univ.erase i0).sum (fun i => a i) := by
            symm
            exact
              (Finset.add_sum_erase (s := Finset.univ) (f := fun i => a i) (a := i0)
                (by exact Finset.mem_univ i0))
          have hsum_erase :
              (Finset.univ.erase i0).sum (fun i => a i) =
                (Finset.univ.erase i0).sum (fun i => a' i) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
            simp [a, a', hne]
          have ha_i0 : a i0 = p.2 - (Finset.univ.erase i0).sum (fun j => a' j) := by
            simp [a]
          calc
            Finset.univ.sum (fun i => a i) =
                a i0 + (Finset.univ.erase i0).sum (fun i => a i) := hsum_a
            _ = (p.2 - (Finset.univ.erase i0).sum (fun j => a' j)) +
                  (Finset.univ.erase i0).sum (fun i => a' i) := by
              simp [ha_i0, hsum_erase]
            _ = p.2 := by
              linarith
        have ha_lt : ∀ i ≠ i0, ((a i : Real) : EReal) < f0_plus i (p.1 i) := by
          intro i hi
          simpa [a, hi] using ha'_lt i hi
        have ha_i0 : ((a i0 : Real) : EReal) < f0_plus i0 (p.1 i0) := by
          simp [htop]
        have hnot_mem :
            (p.1 i0, a i0) ∉
              Set.rayRecessionCone ℝ (realEpigraph (f i0)) := by
          intro hmem
          have hmem' :
              (p.1 i0, a i0) ∈
                realEpigraph (f0_plus i0) := by
            simpa [hrec_i i0] using hmem
          have hle :
              f0_plus i0 (p.1 i0) ≤ (a i0 : EReal) :=
            mem_realEpigraph.mp hmem'
          exact (not_lt_of_ge hle) ha_i0
        rcases
            Set.exists_realEpigraph_violation_of_not_mem_rayRecessionCone
              (f := f i0) (v := p.1 i0) (a := a i0) hnot_mem with
          ⟨x0, μ0, t, ht, hgt0, hx0⟩
        have htpos : 0 < t := by
          by_contra hle
          have ht0 : t = 0 := by
            exact le_antisymm (le_of_not_gt hle) ht
          subst ht0
          have : f i0 x0 > (μ0 : EReal) := by
            simpa using hgt0
          exact (not_lt_of_ge hx0) this
        by_cases htopi0 : f i0 (x0 + t • p.1 i0) = (⊤ : EReal)
        · classical
          choose q hq using hne_epi
          let x' : Fin m → E := fun i => (q i).1
          let μ' : Fin m → Real := fun i => (q i).2
          have hx' :
              ∀ i, (x' i, μ' i) ∈ realEpigraph (f i) := by
            intro i
            simpa [x', μ'] using hq i
          let x : Fin m → E := fun i => if h : i = i0 then x0 else x' i
          let μ : Fin m → Real := fun i => if h : i = i0 then μ0 else μ' i
          have hxle : ∀ i, f i (x i) ≤ (μ i : EReal) := by
            intro i
            by_cases h : i = i0
            · subst h
              simpa [x, μ] using hx0
            · have hx'' : f i (x' i) ≤ (μ' i : EReal) :=
                mem_realEpigraph.mp (hx' i)
              simpa [x, μ, h] using hx''
          have hxg :
              g x ≤ Finset.univ.sum (fun i => (μ i : EReal)) := by
            have hsum :
                Finset.univ.sum (fun i => f i (x i)) ≤
                  Finset.univ.sum (fun i => (μ i : EReal)) := by
              refine Finset.sum_le_sum ?_
              intro i hi
              exact hxle i
            dsimp [g]
            exact hsum
          have hmem' :
              (x, Finset.univ.sum (fun i => μ i)) ∈
                realEpigraph g := by
            exact mem_realEpigraph.mpr (by simpa only [ereal_sum_coe] using hxg)
          have hmem'' := Set.mem_rayRecessionCone_iff.mp hp hmem' t ht
          have hmem''' :
              g (x + t • p.1) ≤
                (Finset.univ.sum (fun i => μ i) + t * p.2 : EReal) := by
            exact hmem''
          have hbot' :
              ∀ i ∈ (Finset.univ : Finset (Fin m)),
                f i (x i + t • p.1 i) ≠ (⊥ : EReal) := by
            intro i hi
            exact hnotbot i (x i + t • p.1 i)
          have hsum_top :
              Finset.univ.sum (fun i => f i (x i + t • p.1 i)) = (⊤ : EReal) :=
            sum_eq_top_of_term_top Finset.univ
              (fun i => f i (x i + t • p.1 i))
              (i := i0) (by simp) (by simp [x, htopi0]) hbot'
          have htop_le :
              (⊤ : EReal) ≤
                (Finset.univ.sum (fun i => μ i) + t * p.2 : EReal) := by
            simpa [g, hsum_top] using hmem'''
          apply (EReal.coe_lt_top ((∑ i, μ i) + t * p.2)).not_ge
          simpa only [ereal_sum_coe, ← EReal.coe_mul, ← EReal.coe_add] using htop_le
        · have hboti0 : f i0 (x0 + t • p.1 i0) ≠ (⊥ : EReal) :=
            hnotbot i0 (x0 + t • p.1 i0)
          have hβ_eq :
              f i0 (x0 + t • p.1 i0) =
                ((f i0 (x0 + t • p.1 i0)).toReal : EReal) := by
            simpa using (EReal.coe_toReal htopi0 hboti0).symm
          have hgt0' :
              (μ0 + t * a i0 : EReal) <
                ((f i0 (x0 + t • p.1 i0)).toReal : EReal) := by
            have hgt0'' :
                (μ0 + t * a i0 : EReal) < f i0 (x0 + t • p.1 i0) := by
              simpa [gt_iff_lt] using hgt0
            convert hgt0'' using 1
            exact hβ_eq.symm
          let gap : Real :=
            (f i0 (x0 + t • p.1 i0)).toReal - (μ0 + t * a i0)
          have hgap : 0 < gap := by
            have hgt0_real :
                μ0 + t * a i0 < (f i0 (x0 + t • p.1 i0)).toReal :=
              (EReal.coe_lt_coe_iff).1 hgt0'
            dsimp [gap]
            linarith
          let ε : Fin m → Real := fun i => if i = i0 then 0 else gap / (2 * (m : Real))
          have hdenom : 0 < (2 : Real) * (m : Real) := by
            have hmpos : (0 : Real) < (m : Real) := by exact_mod_cast hm'
            linarith
          have hεpos : ∀ i ≠ i0, 0 < ε i := by
            intro i hi
            have hpos : 0 < gap / (2 * (m : Real)) := by
              exact div_pos hgap hdenom
            simpa [ε, hi] using hpos
          have hrec_tight :
              ∀ i ≠ i0,
                ∃ x : E, ∃ μ : Real,
                  f i x ≤ (μ : EReal) ∧
                    ((μ + t * a i - ε i : Real) : EReal) ≤ f i (x + t • p.1 i) := by
            intro i hi
            have ha_i : ((a i : Real) : EReal) < f0_plus i (p.1 i) := ha_lt i hi
            exact
              Set.exists_realEpigraph_approx_at_step (f := f i) (f0_plus := f0_plus i)
                (hrec_i i) (hconv_i i)
                (v := p.1 i) (a := a i) ha_i (t := t) htpos (ε := ε i)
                (hε := hεpos i hi)
          classical
          choose x' μ' hx' using hrec_tight
          let x : Fin m → E := fun i => if h : i = i0 then x0 else x' i h
          let μ : Fin m → Real := fun i => if h : i = i0 then μ0 else μ' i h
          have hxi0 : x i0 = x0 := by
            simp [x]
          have hμi0 : μ i0 = μ0 := by
            simp [μ]
          have hxle : ∀ i, f i (x i) ≤ (μ i : EReal) := by
            intro i
            by_cases h : i = i0
            · subst h
              simpa [x, μ] using hx0
            · have hx'' : f i (x' i h) ≤ (μ' i h : EReal) :=
                (hx' i h).1
              simpa [x, μ, h] using hx''
          have hslack :
              ∀ i ≠ i0,
                ((μ i + t * a i - ε i : Real) : EReal) ≤ f i (x i + t • p.1 i) := by
            intro i hi
            have hx'' := (hx' i hi).2
            simpa [x, μ, hi] using hx''
          have hxg :
              g x ≤ Finset.univ.sum (fun i => (μ i : EReal)) := by
            have hsum :
                Finset.univ.sum (fun i => f i (x i)) ≤
                  Finset.univ.sum (fun i => (μ i : EReal)) := by
              refine Finset.sum_le_sum ?_
              intro i hi
              exact hxle i
            dsimp [g]
            exact hsum
          have hmem' :
              (x, Finset.univ.sum (fun i => μ i)) ∈
                realEpigraph g := by
            exact mem_realEpigraph.mpr (by simpa only [ereal_sum_coe] using hxg)
          have hmem'' := Set.mem_rayRecessionCone_iff.mp hp hmem' t ht
          have hmem''' :
              g (x + t • p.1) ≤
                (Finset.univ.sum (fun i => μ i) + t * p.2 : EReal) := by
            exact hmem''
          -- If any component is `⊤`, the sum is `⊤` and we get a contradiction immediately.
          by_cases htopg :
              ∃ i, f i (x i + t • p.1 i) = (⊤ : EReal)
          · rcases htopg with ⟨i1, htop1⟩
            have hbot' :
                ∀ i ∈ (Finset.univ : Finset (Fin m)),
                  f i (x i + t • p.1 i) ≠ (⊥ : EReal) := by
              intro i hi
              exact hnotbot i (x i + t • p.1 i)
            have hsum_top :
                Finset.univ.sum (fun i => f i (x i + t • p.1 i)) = (⊤ : EReal) :=
              sum_eq_top_of_term_top Finset.univ
                (fun i => f i (x i + t • p.1 i))
                (i := i1) (by simp) htop1 hbot'
            have htop_le :
                (⊤ : EReal) ≤
                  (Finset.univ.sum (fun i => μ i) + t * p.2 : EReal) := by
              simpa [g, hsum_top] using hmem'''
            apply (EReal.coe_lt_top ((∑ i, μ i) + t * p.2)).not_ge
            simpa only [ereal_sum_coe, ← EReal.coe_mul, ← EReal.coe_add] using htop_le
          · have hε :
                (Finset.univ.erase i0).sum (fun i => ε i) <
                  (f i0 (x0 + t • p.1 i0)).toReal - (μ0 + t * a i0) := by
              have hsum_eps :
                  (Finset.univ.erase i0).sum (fun i => ε i) =
                    (m - 1 : Real) * (gap / (2 * (m : Real))) := by
                classical
                have hcard : (Finset.univ.erase i0).card = m - 1 := by
                  simp [Finset.card_erase_of_mem]
                have hcard_real :
                    ((Finset.univ.erase i0).card : Real) = (m - 1 : Real) := by
                  have hm1 : (1 : Nat) ≤ m := Nat.succ_le_iff.mp hm'
                  simp [hcard, Nat.cast_sub hm1, Nat.cast_one]
                calc
                  (Finset.univ.erase i0).sum (fun i => ε i) =
                      (Finset.univ.erase i0).sum (fun _ => gap / (2 * (m : Real))) := by
                    refine Finset.sum_congr rfl ?_
                    intro i hi
                    have hi0 : i ≠ i0 := (Finset.mem_erase.mp hi).1
                    simp [ε, hi0]
                  _ =
                      ((Finset.univ.erase i0).card : Real) *
                        (gap / (2 * (m : Real))) := by
                    simp [Finset.sum_const, mul_comm]
                  _ = (m - 1 : Real) * (gap / (2 * (m : Real))) := by
                    rw [hcard_real]
              have hnum_lt : (m - 1 : Real) < (2 : Real) * (m : Real) := by
                have hmpos : (0 : Real) < (m : Real) := by exact_mod_cast hm'
                linarith
              have hratio_lt :
                  (m - 1 : Real) / ((2 : Real) * (m : Real)) < 1 := by
                exact (div_lt_one hdenom).2 hnum_lt
              have hsum' :
                  (m - 1 : Real) * (gap / (2 * (m : Real))) =
                    gap * ((m - 1 : Real) / ((2 : Real) * (m : Real))) := by
                ring
              have hsum_lt :
                  (m - 1 : Real) * (gap / (2 * (m : Real))) < gap := by
                have h := mul_lt_mul_of_pos_left hratio_lt hgap
                simpa [hsum'] using h
              simpa [gap, hsum_eps] using hsum_lt
            exact
              finite_sum_epigraph_contradiction (f := f) (f0_plus := f0_plus) (g := g)
                (hg := rfl) hnotbot hnotbot0 hrec_i (p := p) (i0 := i0) (a := a)
                (x0 := x0) (μ0 := μ0) (t := t) hgt0 hx0 ha_sum (x := x) (μ := μ) hxi0
                hμi0 hxle (ε := ε) hslack hε hmem''' htopg
      · have hnot_top : ∀ i, f0_plus i (p.1 i) ≠ (⊤ : EReal) := by
          intro i htopi
          exact htop ⟨i, htopi⟩
        have hgt_real :
            Finset.univ.sum (fun i => (f0_plus i (p.1 i)).toReal) > p.2 := by
          exact
            (EReal.coe_lt_fintype_sum_iff (β := fun i => f0_plus i (p.1 i)) (α := p.2) hnot_top hbot).1
              hgt
        let i0 : Fin m := ⟨0, hm'⟩
        obtain ⟨a, ha_lt, ha_sum⟩ :=
          Real.exists_sum_eq_of_lt_sum (m := m) (hm := hm') (r := fun i =>
            (f0_plus i (p.1 i)).toReal) (α := p.2) hgt_real
        have ha_lt_ereal : ∀ i, ((a i : Real) : EReal) < f0_plus i (p.1 i) := by
          intro i
          have hβ_eq :
              f0_plus i (p.1 i) =
                ((f0_plus i (p.1 i)).toReal : EReal) := by
            simpa using
              (EReal.coe_toReal (hnot_top i) (hbot i)).symm
          have hlt' :
              ((a i : Real) : EReal) <
                ((f0_plus i (p.1 i)).toReal : EReal) :=
            (EReal.coe_lt_coe_iff).2 (ha_lt i)
          rw [hβ_eq]
          exact hlt'
        have hnot_mem :
            (p.1 i0, a i0) ∉
              Set.rayRecessionCone ℝ (realEpigraph (f i0)) := by
          intro hmem
          have hmem' :
              (p.1 i0, a i0) ∈
                realEpigraph (f0_plus i0) := by
            simpa [hrec_i i0] using hmem
          have hle :
              f0_plus i0 (p.1 i0) ≤ (a i0 : EReal) :=
            mem_realEpigraph.mp hmem'
          exact (not_lt_of_ge hle) (ha_lt_ereal i0)
        rcases
            Set.exists_realEpigraph_violation_of_not_mem_rayRecessionCone
              (f := f i0) (v := p.1 i0) (a := a i0) hnot_mem with
          ⟨x0, μ0, t, ht, hgt0, hx0⟩
        have htpos : 0 < t := by
          by_contra hle
          have ht0 : t = 0 := by
            exact le_antisymm (le_of_not_gt hle) ht
          subst ht0
          have : f i0 x0 > (μ0 : EReal) := by
            simpa using hgt0
          exact (not_lt_of_ge hx0) this
        by_cases htopi0 : f i0 (x0 + t • p.1 i0) = (⊤ : EReal)
        · classical
          choose q hq using hne_epi
          let x' : Fin m → E := fun i => (q i).1
          let μ' : Fin m → Real := fun i => (q i).2
          have hx' :
              ∀ i, (x' i, μ' i) ∈ realEpigraph (f i) := by
            intro i
            simpa [x', μ'] using hq i
          let x : Fin m → E := fun i => if h : i = i0 then x0 else x' i
          let μ : Fin m → Real := fun i => if h : i = i0 then μ0 else μ' i
          have hxle : ∀ i, f i (x i) ≤ (μ i : EReal) := by
            intro i
            by_cases h : i = i0
            · subst h
              simpa [x, μ] using hx0
            · have hx'' : f i (x' i) ≤ (μ' i : EReal) :=
                mem_realEpigraph.mp (hx' i)
              simpa [x, μ, h] using hx''
          have hxg :
              g x ≤ Finset.univ.sum (fun i => (μ i : EReal)) := by
            have hsum :
                Finset.univ.sum (fun i => f i (x i)) ≤
                  Finset.univ.sum (fun i => (μ i : EReal)) := by
              refine Finset.sum_le_sum ?_
              intro i hi
              exact hxle i
            dsimp [g]
            exact hsum
          have hmem' :
              (x, Finset.univ.sum (fun i => μ i)) ∈
                realEpigraph g := by
            exact mem_realEpigraph.mpr (by simpa only [ereal_sum_coe] using hxg)
          have hmem'' := Set.mem_rayRecessionCone_iff.mp hp hmem' t ht
          have hmem''' :
              g (x + t • p.1) ≤
                (Finset.univ.sum (fun i => μ i) + t * p.2 : EReal) := by
            exact hmem''
          have hbot' :
              ∀ i ∈ (Finset.univ : Finset (Fin m)),
                f i (x i + t • p.1 i) ≠ (⊥ : EReal) := by
            intro i hi
            exact hnotbot i (x i + t • p.1 i)
          have hsum_top :
              Finset.univ.sum (fun i => f i (x i + t • p.1 i)) = (⊤ : EReal) :=
            sum_eq_top_of_term_top Finset.univ
              (fun i => f i (x i + t • p.1 i))
              (i := i0) (by simp) (by simp [x, htopi0]) hbot'
          have htop_le :
              (⊤ : EReal) ≤
                (Finset.univ.sum (fun i => μ i) + t * p.2 : EReal) := by
            simpa [g, hsum_top] using hmem'''
          apply (EReal.coe_lt_top ((∑ i, μ i) + t * p.2)).not_ge
          simpa only [ereal_sum_coe, ← EReal.coe_mul, ← EReal.coe_add] using htop_le
        · have hboti0 : f i0 (x0 + t • p.1 i0) ≠ (⊥ : EReal) :=
            hnotbot i0 (x0 + t • p.1 i0)
          have hβ_eq :
              f i0 (x0 + t • p.1 i0) =
                ((f i0 (x0 + t • p.1 i0)).toReal : EReal) := by
            simpa using (EReal.coe_toReal htopi0 hboti0).symm
          have hgt0' :
              (μ0 + t * a i0 : EReal) <
                ((f i0 (x0 + t • p.1 i0)).toReal : EReal) := by
            have hgt0'' :
                (μ0 + t * a i0 : EReal) < f i0 (x0 + t • p.1 i0) := by
              simpa [gt_iff_lt] using hgt0
            convert hgt0'' using 1
            exact hβ_eq.symm
          let gap : Real :=
            (f i0 (x0 + t • p.1 i0)).toReal - (μ0 + t * a i0)
          have hgap : 0 < gap := by
            have hgt0_real :
                μ0 + t * a i0 < (f i0 (x0 + t • p.1 i0)).toReal :=
              (EReal.coe_lt_coe_iff).1 hgt0'
            dsimp [gap]
            linarith
          let ε : Fin m → Real := fun i => if i = i0 then 0 else gap / (2 * (m : Real))
          have hdenom : 0 < (2 : Real) * (m : Real) := by
            have hmpos : (0 : Real) < (m : Real) := by exact_mod_cast hm'
            linarith
          have hεpos : ∀ i ≠ i0, 0 < ε i := by
            intro i hi
            have hpos : 0 < gap / (2 * (m : Real)) := by
              exact div_pos hgap hdenom
            simpa [ε, hi] using hpos
          have hrec_tight :
              ∀ i ≠ i0,
                ∃ x : E, ∃ μ : Real,
                  f i x ≤ (μ : EReal) ∧
                    ((μ + t * a i - ε i : Real) : EReal) ≤ f i (x + t • p.1 i) := by
            intro i hi
            have ha_i : ((a i : Real) : EReal) < f0_plus i (p.1 i) := ha_lt_ereal i
            exact
              Set.exists_realEpigraph_approx_at_step (f := f i) (f0_plus := f0_plus i)
                (hrec_i i) (hconv_i i)
                (v := p.1 i) (a := a i) ha_i (t := t) htpos (ε := ε i)
                (hε := hεpos i hi)
          classical
          choose x' μ' hx' using hrec_tight
          let x : Fin m → E := fun i => if h : i = i0 then x0 else x' i h
          let μ : Fin m → Real := fun i => if h : i = i0 then μ0 else μ' i h
          have hxi0 : x i0 = x0 := by
            simp [x]
          have hμi0 : μ i0 = μ0 := by
            simp [μ]
          have hxle : ∀ i, f i (x i) ≤ (μ i : EReal) := by
            intro i
            by_cases h : i = i0
            · subst h
              simpa [x, μ] using hx0
            · have hx'' : f i (x' i h) ≤ (μ' i h : EReal) :=
                (hx' i h).1
              simpa [x, μ, h] using hx''
          have hslack :
              ∀ i ≠ i0,
                ((μ i + t * a i - ε i : Real) : EReal) ≤ f i (x i + t • p.1 i) := by
            intro i hi
            have hx'' := (hx' i hi).2
            simpa [x, μ, hi] using hx''
          have hxg :
              g x ≤ Finset.univ.sum (fun i => (μ i : EReal)) := by
            have hsum :
                Finset.univ.sum (fun i => f i (x i)) ≤
                  Finset.univ.sum (fun i => (μ i : EReal)) := by
              refine Finset.sum_le_sum ?_
              intro i hi
              exact hxle i
            dsimp [g]
            exact hsum
          have hmem' :
              (x, Finset.univ.sum (fun i => μ i)) ∈
                realEpigraph g := by
            exact mem_realEpigraph.mpr (by simpa only [ereal_sum_coe] using hxg)
          have hmem'' := Set.mem_rayRecessionCone_iff.mp hp hmem' t ht
          have hmem''' :
              g (x + t • p.1) ≤
                (Finset.univ.sum (fun i => μ i) + t * p.2 : EReal) := by
            exact hmem''
          -- If any component is `⊤`, the sum is `⊤` and we get a contradiction immediately.
          by_cases htopg :
              ∃ i, f i (x i + t • p.1 i) = (⊤ : EReal)
          · rcases htopg with ⟨i1, htop1⟩
            have hbot' :
                ∀ i ∈ (Finset.univ : Finset (Fin m)),
                  f i (x i + t • p.1 i) ≠ (⊥ : EReal) := by
              intro i hi
              exact hnotbot i (x i + t • p.1 i)
            have hsum_top :
                Finset.univ.sum (fun i => f i (x i + t • p.1 i)) = (⊤ : EReal) :=
              sum_eq_top_of_term_top Finset.univ
                (fun i => f i (x i + t • p.1 i))
                (i := i1) (by simp) htop1 hbot'
            have htop_le :
                (⊤ : EReal) ≤
                  (Finset.univ.sum (fun i => μ i) + t * p.2 : EReal) := by
              simpa [g, hsum_top] using hmem'''
            apply (EReal.coe_lt_top ((∑ i, μ i) + t * p.2)).not_ge
            simpa only [ereal_sum_coe, ← EReal.coe_mul, ← EReal.coe_add] using htop_le
          · have hε :
                (Finset.univ.erase i0).sum (fun i => ε i) <
                  (f i0 (x0 + t • p.1 i0)).toReal - (μ0 + t * a i0) := by
              have hsum_eps :
                  (Finset.univ.erase i0).sum (fun i => ε i) =
                    (m - 1 : Real) * (gap / (2 * (m : Real))) := by
                classical
                have hcard : (Finset.univ.erase i0).card = m - 1 := by
                  simp [Finset.card_erase_of_mem]
                have hcard_real :
                    ((Finset.univ.erase i0).card : Real) = (m - 1 : Real) := by
                  have hm1 : (1 : Nat) ≤ m := Nat.succ_le_iff.mp hm'
                  simp [hcard, Nat.cast_sub hm1, Nat.cast_one]
                calc
                  (Finset.univ.erase i0).sum (fun i => ε i) =
                      (Finset.univ.erase i0).sum (fun _ => gap / (2 * (m : Real))) := by
                    refine Finset.sum_congr rfl ?_
                    intro i hi
                    have hi0 : i ≠ i0 := (Finset.mem_erase.mp hi).1
                    simp [ε, hi0]
                  _ =
                      ((Finset.univ.erase i0).card : Real) *
                        (gap / (2 * (m : Real))) := by
                    simp [Finset.sum_const, mul_comm]
                  _ = (m - 1 : Real) * (gap / (2 * (m : Real))) := by
                    rw [hcard_real]
              have hnum_lt : (m - 1 : Real) < (2 : Real) * (m : Real) := by
                have hmpos : (0 : Real) < (m : Real) := by exact_mod_cast hm'
                linarith
              have hratio_lt :
                  (m - 1 : Real) / ((2 : Real) * (m : Real)) < 1 := by
                exact (div_lt_one hdenom).2 hnum_lt
              have hsum' :
                  (m - 1 : Real) * (gap / (2 * (m : Real))) =
                    gap * ((m - 1 : Real) / ((2 : Real) * (m : Real))) := by
                ring
              have hsum_lt :
                  (m - 1 : Real) * (gap / (2 * (m : Real))) < gap := by
                have h := mul_lt_mul_of_pos_left hratio_lt hgap
                simpa [hsum'] using h
              simpa [gap, hsum_eps] using hsum_lt
            exact
              finite_sum_epigraph_contradiction (f := f) (f0_plus := f0_plus) (g := g)
                (hg := rfl) hnotbot hnotbot0 hrec_i (p := p) (i0 := i0) (a := a) (x0 := x0)
                (μ0 := μ0) (t := t) hgt0 hx0 ha_sum (x := x) (μ := μ) hxi0 hμi0 hxle
                (ε := ε) hslack hε hmem''' htopg
    · intro hp
      have hsplit :
          ∃ a : Fin m → Real,
            (∀ i, f0_plus i (p.1 i) ≤ (a i : EReal)) ∧
            Finset.univ.sum (fun i => a i) = p.2 := by
        have hsum :
            Finset.univ.sum (fun i => f0_plus i (p.1 i)) ≤ (p.2 : EReal) := by
          exact hp
        have hbot : ∀ i, f0_plus i (p.1 i) ≠ (⊥ : EReal) := by
          intro i
          exact hnotbot0 i (p.1 i)
        exact EReal.exists_real_sum_eq_of_sum_le (m := m) (hm := hm') (β := fun i => f0_plus i (p.1 i))
          (α := p.2) hbot hsum
      rcases hsplit with ⟨a, ha_le, ha_sum⟩
      have hrec :
          ∀ i, (p.1 i, a i) ∈
            Set.rayRecessionCone ℝ (realEpigraph (f i)) := by
        intro i
        have hmem :
            (p.1 i, a i) ∈
              realEpigraph (f0_plus i) := by
          exact mem_realEpigraph.mpr (ha_le i)
        have hmem' :
            (p.1 i, a i) ∈
              Set.rayRecessionCone ℝ (realEpigraph (f i)) := by
          simpa [hrec_i i] using hmem
        exact hmem'
      have hrec_sum :
          (p.1, Finset.univ.sum (fun i => a i)) ∈
            Set.rayRecessionCone ℝ (realEpigraph g) := by
        exact
          Set.mem_rayRecessionCone_realEpigraph_sum_pi hm' hnotbot hrec
      simpa [ha_sum] using hrec_sum

/-- For a nonempty subset of a real module, the recession cone of the real-height
epigraph of its extended indicator is the epigraph of the indicator of its recession cone. -/
theorem Set.rayRecessionCone_realEpigraph_extendedIndicator
    {E : Type*} [AddCommGroup E] [Module ℝ E] {C : Set E} (hC : C.Nonempty) :
    Set.rayRecessionCone ℝ (realEpigraph (extendedIndicator C)) =
      realEpigraph (extendedIndicator (Set.rayRecessionCone ℝ C)) := by
  simp only [realEpigraph, extendedIndicator_real_epigraph_set_eq]
  ext p
  change p ∈ Set.rayRecessionCone ℝ (C ×ˢ Set.Ici (0 : ℝ)) ↔
    p.1 ∈ Set.rayRecessionCone ℝ C ∧ 0 ≤ p.2
  constructor
  · intro hp
    have hp' := Set.mem_rayRecessionCone_iff.mp hp
    refine ⟨Set.mem_rayRecessionCone_iff.mpr ?_, ?_⟩
    · intro x hx t ht
      have h := hp' (x := (x, 0)) ⟨hx, by simp⟩ t ht
      exact h.1
    · obtain ⟨x, hx⟩ := hC
      have h := hp' (x := (x, 0)) ⟨hx, by simp⟩ 1 zero_le_one
      simpa using h.2
  · rintro ⟨hp, hp₂⟩
    apply Set.mem_rayRecessionCone_iff.mpr
    intro q hq t ht
    exact ⟨Set.mem_rayRecessionCone_iff.mp hp hq.1 t ht,
      add_nonneg hq.2 (mul_nonneg ht hp₂)⟩

/-- A proper epigraph has no negative vertical recession direction. -/
lemma no_neg_vertical_recession_epigraph {n : Nat} {f : (Fin n → Real) → EReal}
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f) {μ : Real}
    (hμ : μ < 0) :
    (0, μ) ∉ Set.rayRecessionCone ℝ (epigraph (Set.univ : Set (Fin n → Real)) f) := by
  classical
  intro hmem
  rcases hproper.2.1 with ⟨p, hp⟩
  have hle : f p.1 ≤ (p.2 : EReal) := (mem_epigraph_univ_iff (f := f)).1 hp
  have hnotbot : f p.1 ≠ (⊥ : EReal) := hproper.2.2 p.1 (by simp)
  cases hfx : f p.1 using EReal.rec with
  | bot =>
      exact (hnotbot hfx)
  | top =>
      refine (not_top_le_coe (r := p.2) ?_)
      rw [← hfx]
      exact hle
  | coe r =>
      have hp' : (p.1, r) ∈ epigraph (Set.univ : Set (Fin n → Real)) f := by
        exact (mem_epigraph_univ_iff (f := f)).2 (by simp [hfx])
      have hmem' :=
        Set.mem_rayRecessionCone_iff.mp hmem hp' 1 zero_le_one
      have hmem'' :
          (p.1, r + μ) ∈ epigraph (Set.univ : Set (Fin n → Real)) f := by
        simpa using hmem'
      have hle' : f p.1 ≤ ((r + μ : Real) : EReal) :=
        (mem_epigraph_univ_iff (f := f)).1 hmem''
      have hlt : (r + μ : Real) < r := by linarith
      have hlt' : ((r + μ : Real) : EReal) < (r : EReal) :=
        (EReal.coe_lt_coe_iff).2 hlt
      have hnotle : ¬ (r : EReal) ≤ ((r + μ : Real) : EReal) := not_le_of_gt hlt'
      exact hnotle (by simpa [hfx] using hle')
