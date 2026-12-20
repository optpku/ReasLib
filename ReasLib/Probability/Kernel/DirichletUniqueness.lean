/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Kernel.Harmonic
public import ReasLib.Probability.Kernel.Reachability
import Mathlib.Tactic.Linarith

/-!
# Uniqueness for the Dirichlet problem of a Markov kernel

For an irreducible Markov kernel on a countable space with measurable singletons,
a real-valued function that is harmonic off a nonempty boundary with finite
complement is determined by its boundary values. A positive interior maximum of
a harmonic function propagates along transitions of positive mass, and
irreducibility forces it to reach the boundary.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 19.
-/

public section

open MeasureTheory
open scoped ENNReal ProbabilityTheory

namespace ProbabilityTheory

variable {E : Type*}

/-- A function that vanishes on `A` and takes a positive value attains a positive global
maximum outside `A` when the complement is finite. -/
private lemma existsPositiveGlobalMaximumOutside_of_boundaryZero
    {A : Set E} {f : E → ℝ} (hA_finite : Aᶜ.Finite) (hzero : Set.EqOn f 0 A)
    (hpos : ∃ x, 0 < f x) :
    ∃ x₀, x₀ ∉ A ∧ 0 < f x₀ ∧ IsGreatest (Set.range f) (f x₀) := by
  classical
  rcases hpos with ⟨x, hxpos⟩
  have hxA : x ∉ A := by
    intro hxA
    have hxzero : f x = 0 := hzero hxA
    linarith
  let s : Finset E := hA_finite.toFinset
  have hs_nonempty : s.Nonempty := ⟨x, by simpa [s] using hxA⟩
  obtain ⟨x₀, hx₀mem, hx₀max⟩ := Finset.exists_max_image s f hs_nonempty
  have hx₀A : x₀ ∉ A := by
    simpa [s] using hx₀mem
  have hx₀max' : ∀ z, z ∉ A → f z ≤ f x₀ := by
    intro z hz
    exact hx₀max z (by simpa [s] using hz)
  have hx₀pos : 0 < f x₀ := by
    have hle : f x ≤ f x₀ := hx₀max' x hxA
    linarith
  refine ⟨x₀, hx₀A, hx₀pos, ?_⟩
  refine ⟨⟨x₀, rfl⟩, ?_⟩
  rintro _ ⟨z, rfl⟩
  by_cases hzA : z ∈ A
  · have hzzero : f z = 0 := hzero hzA
    linarith
  · exact hx₀max' z hzA

variable [MeasurableSpace E]

/-- A positive singleton transition from a global maximizer outside the boundary preserves
the maximum of a harmonic function. -/
private lemma value_eq_of_positiveTransition_from_globalMaximum
    {κ : Kernel E E} (hκ : IsMarkovKernel κ) {A : Set E} {f : E → ℝ} {x y : E}
    (hf : IsHarmonicOutside κ A f) (hx : x ∉ A) (hmax : ∀ z, f z ≤ f x)
    (hxy : 0 < κ x ({y} : Set E)) : f y = f x := by
  obtain ⟨hf_int, hf_eq⟩ := hf hx
  have hmass := (hκ.isProbabilityMeasure x).measure_univ
  have hfinite : IsFiniteMeasure (κ x) := ⟨by rw [hmass]; exact ENNReal.one_lt_top⟩
  have hconst : Integrable (fun _ : E ↦ f x) (κ x) :=
    integrable_const_iff.mpr (Or.inr hfinite)
  have hgap_int : Integrable (fun z ↦ f x - f z) (κ x) := hconst.sub' hf_int
  have hgap_zero : ∫ z, (f x - f z) ∂κ x = 0 := by
    rw [integral_sub hconst hf_int, integral_const, Measure.real, hmass,
      ENNReal.toReal_one, one_smul, ← hf_eq, sub_self]
  refine le_antisymm (hmax y) (le_of_not_gt ?_)
  intro hlt
  have hsubset : ({y} : Set E) ⊆ Function.support (fun z ↦ f x - f z) := by
    intro z hz
    have hzy := Set.mem_singleton_iff.mp hz
    subst z
    exact (sub_pos.mpr hlt).ne'
  have hgap_pos := (integral_pos_iff_support_of_nonneg
    (fun z ↦ sub_nonneg.mpr (hmax z)) hgap_int).mpr (hxy.trans_le (measure_mono hsubset))
  rw [hgap_zero] at hgap_pos
  exact (lt_irrefl 0 hgap_pos).elim

variable [MeasurableSingletonClass E]

/-- A set closed under positive singleton steps contains every state reached from it
with positive singleton mass at any time. -/
private lemma mem_of_powSingletonMass_pos_of_stepClosed [Countable E]
    {κ : Kernel E E} {S : Set E} {x y : E} (hx : x ∈ S)
    (hstep : ∀ ⦃a b : E⦄, a ∈ S → 0 < κ a ({b} : Set E) → b ∈ S)
    {n : ℕ} (hxy : 0 < (κ ^ n) x ({y} : Set E)) : y ∈ S := by
  induction n generalizing x y with
  | zero =>
      by_cases hyx : y = x
      · simpa [hyx] using hx
      · have hzero : (κ ^ 0) x ({y} : Set E) = 0 := by
          have hxnot : x ∉ ({y} : Set E) := by
            simpa [Set.mem_singleton_iff, eq_comm] using hyx
          change (Kernel.id x) ({y} : Set E) = 0
          rw [Kernel.id_apply, Measure.dirac_apply' _ (measurableSet_singleton y)]
          simp [hxnot]
        rw [hzero] at hxy
        exact (lt_irrefl 0 hxy).elim
  | succ n ih =>
      obtain ⟨z, hxz, hzy⟩ := Kernel.exists_pos_pow_succ_midpoint hxy
      exact hstep (ih hx hxz) hzy

variable [Countable E]

/-- A function harmonic outside a nonempty set with finite complement for an irreducible
Markov kernel is nonpositive if it vanishes on that set. -/
private lemma harmonicOutside_nonpos_of_boundaryZero_of_irreducible
    {κ : Kernel E E} (hκ : IsMarkovKernel κ)
    [Kernel.IsIrreducible (Measure.count : Measure E) κ]
    {A : Set E} {f : E → ℝ} (hA_nonempty : A.Nonempty) (hA_finite : Aᶜ.Finite)
    (hf : IsHarmonicOutside κ A f) (hzero : Set.EqOn f 0 A) : ∀ x, f x ≤ 0 := by
  intro x
  by_contra hx
  obtain ⟨x₀, hx₀A, hx₀pos, hx₀max⟩ :=
    existsPositiveGlobalMaximumOutside_of_boundaryZero hA_finite hzero ⟨x, lt_of_not_ge hx⟩
  let S : Set E := {z | f z = f x₀}
  have hx₀S : x₀ ∈ S := rfl
  have hstep : ∀ ⦃a b : E⦄, a ∈ S → 0 < κ a ({b} : Set E) → b ∈ S := by
    intro a b ha hab
    change f a = f x₀ at ha
    have haA : a ∉ A := by
      intro ha_mem
      have hzero_a : f a = 0 := hzero ha_mem
      linarith
    have hmax_at_a (z : E) : f z ≤ f a := by
      rw [ha]
      exact hx₀max.2 ⟨z, rfl⟩
    exact (value_eq_of_positiveTransition_from_globalMaximum hκ hf haA hmax_at_a hab).trans ha
  obtain ⟨a, haA⟩ := hA_nonempty
  obtain ⟨n, hn⟩ := exists_mem_positiveTransitionStepSet κ x₀ a
  have haS : a ∈ S :=
    mem_of_powSingletonMass_pos_of_stepClosed hx₀S hstep
      ((mem_positiveTransitionStepSet_iff κ x₀ a n).mp hn)
  change f a = f x₀ at haS
  have hzero_a : f a = 0 := hzero haA
  linarith

/-- A function harmonic outside a nonempty boundary with finite complement for an irreducible
Markov kernel vanishes everywhere if its boundary values are zero. -/
private lemma harmonicOutside_eq_zero_of_boundaryZero_of_irreducible
    {κ : Kernel E E} (hκ : IsMarkovKernel κ)
    [Kernel.IsIrreducible (Measure.count : Measure E) κ]
    {A : Set E} {f : E → ℝ} (hA_nonempty : A.Nonempty) (hA_finite : Aᶜ.Finite)
    (hf : IsHarmonicOutside κ A f) (hzero : Set.EqOn f 0 A) : f = 0 := by
  have hnonpos :=
    harmonicOutside_nonpos_of_boundaryZero_of_irreducible hκ hA_nonempty hA_finite hf hzero
  have hzero_harm : IsHarmonicOutside κ A (0 : E → ℝ) := by
    intro x hx
    exact ⟨integrable_zero E ℝ (κ x), by simp⟩
  -- The negative is harmonic as well, so the one-sided principle bounds it by zero.
  have hneg_harm : IsHarmonicOutside κ A (-f) := by
    simpa only [neg_one_smul, zero_smul, add_zero] using hf.smul_add hzero_harm (-1) 0
  have hneg_zero : Set.EqOn (-f) 0 A := by
    intro x hx
    have hxzero : f x = 0 := hzero hx
    simp [hxzero]
  have hneg_nonpos :=
    harmonicOutside_nonpos_of_boundaryZero_of_irreducible
      hκ hA_nonempty hA_finite hneg_harm hneg_zero
  funext x
  exact le_antisymm (hnonpos x) (neg_nonpos.mp (hneg_nonpos x))

/-- For a Markov kernel on a countable space with measurable singletons, irreducibility with
respect to counting measure implies that two real-valued functions harmonic outside a
nonempty boundary with finite complement are equal if they agree on the boundary. -/
theorem IsHarmonicOutside.eq_of_eqOn_of_irreducible
    {κ : Kernel E E} {A : Set E} {f g : E → ℝ} (hf : IsHarmonicOutside κ A f)
    (hκ : IsMarkovKernel κ) [Kernel.IsIrreducible (Measure.count : Measure E) κ]
    (hA_nonempty : A.Nonempty) (hA_finite : Aᶜ.Finite) (hg : IsHarmonicOutside κ A g)
    (heq : Set.EqOn f g A) : f = g := by
  have hdiff_harm : IsHarmonicOutside κ A (f - g) := by
    simpa only [sub_eq_add_neg, one_smul, neg_one_smul] using hf.smul_add hg 1 (-1)
  have hdiff_zero : Set.EqOn (f - g) 0 A := by
    intro x hx
    exact sub_eq_zero.mpr (heq hx)
  have hdiff_eq_zero :=
    harmonicOutside_eq_zero_of_boundaryZero_of_irreducible
      hκ hA_nonempty hA_finite hdiff_harm hdiff_zero
  funext x
  exact sub_eq_zero.mp (congrFun hdiff_eq_zero x)

end ProbabilityTheory
