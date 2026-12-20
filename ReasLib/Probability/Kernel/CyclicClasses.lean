/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Kernel.Reachability
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Cyclic classes of Markov kernels

A cyclic decomposition into classes indexed modulo `d` advances by one class
along each positive one-step transition and by `n` along each positive
`n`-step transition. An irreducible discrete Markov kernel with common positive
period `d` admits such a decomposition. Its classes are unique up to a cyclic
shift of the labels.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 18.
-/

public section

open MeasureTheory
open scoped ENNReal ProbabilityTheory

namespace ProbabilityTheory

variable {E : Type*} [MeasurableSpace E]

/-- A family `C : ZMod d → Set E` is a cyclic class decomposition for `p` if the classes
are nonempty, pairwise disjoint, cover the state space, and each positive one-step singleton
transition advances the class index from `i` to `i + 1`. -/
@[expose] def IsCyclicClassFamily (p : Kernel E E) {d : ℕ+} (C : ZMod d → Set E) : Prop :=
  (∀ i : ZMod d, (C i).Nonempty) ∧
    (Pairwise fun i j ↦ Disjoint (C i) (C j)) ∧
    (⋃ i, C i) = Set.univ ∧
    ∀ ⦃x y : E⦄ ⦃i : ZMod d⦄, (p x) {y} > 0 → x ∈ C i → y ∈ C (i + 1)

/-- On a countable space with measurable singletons, a positive `n`-step singleton
transition advances membership in a cyclic class family by `n` modulo its index modulus. -/
theorem IsCyclicClassFamily.mem_of_step [MeasurableSingletonClass E] [countable : Countable E]
    {p : Kernel E E} {d : ℕ+} {C : ZMod d → Set E} (hC : IsCyclicClassFamily p C)
    {x y : E} {i : ZMod d} {n : ℕ} :
    n ∈ positiveTransitionStepSet p x y → x ∈ C i → y ∈ C (i + n) := by
  classical
  intro hn hx
  induction n generalizing x y i with
  | zero =>
      have hxy : x = y := by
        by_contra hne
        rw [mem_positiveTransitionStepSet_iff, pow_zero] at hn
        change 0 < Kernel.id x {y} at hn
        rw [Kernel.id_apply, Measure.dirac_apply' _ (measurableSet_singleton y)] at hn
        simp [hne] at hn
      simpa [hxy] using hx
  | succ n ih =>
      have hxy := (mem_positiveTransitionStepSet_iff p x y (n + 1)).1 hn
      obtain ⟨z, hxz, hzy⟩ := Kernel.exists_pos_pow_succ_midpoint hxy
      have hz := ih ((mem_positiveTransitionStepSet_iff p x z n).2 hxz) hx
      have hy : y ∈ C ((i + n) + 1) := hC.2.2.2 hzy hz
      simpa [Nat.cast_succ, add_assoc] using hy

/-- Every row of a Markov kernel on a countable space with measurable singletons has
a singleton with positive mass. -/
private theorem exists_pos_singleton_successor [MeasurableSingletonClass E]
    [countable : Countable E] (p : Kernel E E) [IsMarkovKernel p] (x : E) :
    ∃ y : E, 0 < p x ({y} : Set E) := by
  by_contra hsucc
  have hzero (y : E) : p x ({y} : Set E) = 0 :=
    nonpos_iff_eq_zero.1 (not_lt.1 fun hy ↦ hsucc ⟨y, hy⟩)
  have hmass_zero : (p x) Set.univ = 0 := by
    calc
      (p x) Set.univ = ∫⁻ y, (1 : ℝ≥0∞) ∂(p x) := by simp
      _ = ∑' y : E, (1 : ℝ≥0∞) * (p x) ({y} : Set E) := lintegral_countable' _
      _ = 0 := by simp [hzero]
  exact one_ne_zero ((measure_univ (μ := p x)).symm.trans hmass_zero)

/-- Pairwise disjointness forces two class indices containing the same state to agree. -/
private theorem cyclicClass_index_eq
    {p : Kernel E E} {d : ℕ+} {C : ZMod d → Set E} (hC : IsCyclicClassFamily p C)
    {x : E} {i j : ZMod d} (hxi : x ∈ C i) (hxj : x ∈ C j) : i = j := by
  by_contra hij
  exact (Set.disjoint_left.mp (hC.2.1 hij) hxi hxj).elim

variable [DiscreteMeasurableSpace E]
variable (p : Kernel E E) [IsMarkovKernel p]
variable [Kernel.IsIrreducible (Measure.count : Measure E) p]

-- Proof sketch: choose a reference state `x₀`, define `E_i` by the congruence class modulo `d`
-- of the length of a path from `x₀` to `x`, and use irreducibility together with the period
-- condition to show that this is well defined, covers all states, and is advanced by one-step
-- transitions.
/-- A counting-measure-irreducible Markov kernel on a nonempty discrete measurable state space
with common positive period `d` admits a cyclic decomposition into `d` nonempty, pairwise disjoint
classes. Positive one-step transitions advance the class index by one. -/
theorem exists_cyclicClassFamily
    [Nonempty E] (d : ℕ+) (hperiod : HasPeriod p d) :
    ∃ C : ZMod d → Set E, IsCyclicClassFamily p C := by
  classical
  have hcount := Kernel.countable_of_count_irreducible p
  obtain ⟨x₀⟩ := ‹Nonempty E›
  have endpoint (n : ℕ) : ∃ x, n ∈ positiveTransitionStepSet p x₀ x := by
    induction n with
    | zero => exact ⟨x₀, zero_mem_positiveTransitionStepSet_self p x₀⟩
    | succ n ih =>
        obtain ⟨x, hx⟩ := ih
        obtain ⟨y, hy⟩ := exists_pos_singleton_successor (countable := hcount) p x
        have hstep : 1 ∈ positiveTransitionStepSet p x y :=
          (mem_positiveTransitionStepSet_iff p x y 1).2 (by simpa using hy)
        exact ⟨y, positiveTransitionStepSet_add_mem hx hstep⟩
  let C : ZMod d → Set E := fun i ↦
    {x : E | ∃ n : ℕ, n ∈ positiveTransitionStepSet p x₀ x ∧ (n : ZMod d) = i}
  refine ⟨C, ?_⟩
  constructor
  · intro i
    -- Iterate positive one-step transitions to realize each residue.
    obtain ⟨x, hx⟩ := endpoint i.val
    exact ⟨x, i.val, hx, ZMod.natCast_zmod_val i⟩
  constructor
  · intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases (show ∃ n : ℕ, n ∈ positiveTransitionStepSet p x₀ x ∧ (n : ZMod d) = i from hxi) with
      ⟨m, hm, hm_mod⟩
    rcases (show ∃ n : ℕ, n ∈ positiveTransitionStepSet p x₀ x ∧ (n : ZMod d) = j from hxj) with
      ⟨n, hn, hn_mod⟩
    rcases exists_mem_positiveTransitionStepSet p x x₀ with ⟨r, hr⟩
    have hmr : m + r ∈ positiveTransitionStepSet p x₀ x₀ :=
      positiveTransitionStepSet_add_mem hm hr
    have hnr : n + r ∈ positiveTransitionStepSet p x₀ x₀ :=
      positiveTransitionStepSet_add_mem hn hr
    have hmr_mod : Nat.ModEq d (m + r) 0 := by
      rw [Nat.modEq_zero_iff_dvd]
      simpa [hperiod x₀] using
        statePeriod_dvd_of_mem_positiveTransitionStepSet p x₀ hmr
    have hnr_mod : Nat.ModEq d (n + r) 0 := by
      rw [Nat.modEq_zero_iff_dvd]
      simpa [hperiod x₀] using
        statePeriod_dvd_of_mem_positiveTransitionStepSet p x₀ hnr
    have hmn_mod : Nat.ModEq d m n := by
      exact Nat.ModEq.add_right_cancel' r (hmr_mod.trans hnr_mod.symm)
    have hmn_cast : (m : ZMod d) = (n : ZMod d) :=
      (ZMod.natCast_eq_natCast_iff m n d).2 hmn_mod
    exact hij <| by
      calc
        i = (m : ZMod d) := hm_mod.symm
        _ = (n : ZMod d) := hmn_cast
        _ = j := hn_mod
  constructor
  · ext x
    constructor
    · intro _
      simp
    · intro _
      rcases exists_mem_positiveTransitionStepSet p x₀ x with ⟨n, hn⟩
      refine Set.mem_iUnion.mpr ⟨(n : ZMod d), ?_⟩
      change ∃ m : ℕ, m ∈ positiveTransitionStepSet p x₀ x ∧ (m : ZMod d) = (n : ZMod d)
      exact ⟨n, hn, rfl⟩
  · intro x y i hxy hx
    rcases (show ∃ n : ℕ, n ∈ positiveTransitionStepSet p x₀ x ∧ (n : ZMod d) = i from hx) with
      ⟨n, hn, hn_mod⟩
    have hstep : 1 ∈ positiveTransitionStepSet p x y := by
      simpa [mem_positiveTransitionStepSet_iff] using hxy
    have hny : n + 1 ∈ positiveTransitionStepSet p x₀ y :=
      positiveTransitionStepSet_add_mem hn hstep
    change ∃ m : ℕ, m ∈ positiveTransitionStepSet p x₀ y ∧ (m : ZMod d) = i + 1
    refine ⟨n + 1, hny, ?_⟩
    calc
      ((n + 1 : ℕ) : ZMod d) = (n : ZMod d) + 1 := by simp [Nat.cast_add]
      _ = i + 1 := by rw [hn_mod]

-- Proof sketch: fix one state and compare any two decompositions by the class containing that
-- state. Irreducibility forces every other state to lie in the class predicted by the path length
-- modulo `d`, so the two decompositions can differ only by one global cyclic shift.
/-- For a counting-measure-irreducible Markov kernel on a discrete measurable state space,
any two cyclic decompositions indexed by `ZMod d` agree after one uniform cyclic shift. -/
theorem cyclicClassFamily_eq_shift
    (d : ℕ+) (C₁ C₂ : ZMod d → Set E)
    (hC₁ : IsCyclicClassFamily p C₁) (hC₂ : IsCyclicClassFamily p C₂) :
    ∃ k : ZMod d, ∀ i : ZMod d, C₁ i = C₂ (i + k) := by
  classical
  have hcount := Kernel.countable_of_count_irreducible p
  rcases hC₁.1 0 with ⟨x₀, hx₀C₁⟩
  have hx₀C₂_cover : x₀ ∈ ⋃ i : ZMod d, C₂ i := by
    rw [hC₂.2.2.1]
    exact Set.mem_univ x₀
  rcases Set.mem_iUnion.mp hx₀C₂_cover with ⟨k, hx₀C₂⟩
  refine ⟨k, ?_⟩
  intro i
  ext x
  constructor
  · intro hx
    rcases exists_mem_positiveTransitionStepSet p x₀ x with ⟨n, hn⟩
    have hxC₁_n :
        x ∈ C₁ ((0 : ZMod d) + n) :=
      IsCyclicClassFamily.mem_of_step (countable := hcount) hC₁
        hn hx₀C₁
    have hn_eq_i : (n : ZMod d) = i := by
      simpa using cyclicClass_index_eq hC₁ hxC₁_n hx
    have hxC₂_n :
        x ∈ C₂ (k + n) :=
      IsCyclicClassFamily.mem_of_step (countable := hcount) hC₂
        hn hx₀C₂
    simpa only [hn_eq_i, add_comm k i] using hxC₂_n
  · intro hx
    rcases exists_mem_positiveTransitionStepSet p x₀ x with ⟨n, hn⟩
    have hxC₂_n :
        x ∈ C₂ (k + n) :=
      IsCyclicClassFamily.mem_of_step (countable := hcount) hC₂
        hn hx₀C₂
    have hk_add_eq : k + (n : ZMod d) = i + k :=
      cyclicClass_index_eq hC₂ hxC₂_n hx
    rw [add_comm i k] at hk_add_eq
    have hn_eq_i : (n : ZMod d) = i := add_left_cancel hk_add_eq
    have hxC₁_n :
        x ∈ C₁ ((0 : ZMod d) + n) :=
      IsCyclicClassFamily.mem_of_step (countable := hcount) hC₁
        hn hx₀C₁
    simpa [hn_eq_i] using hxC₁_n

end ProbabilityTheory
