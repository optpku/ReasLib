/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Order.LiminfLimsup
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Liminf and limsup of sets

The liminf of a sequence of sets consists of points belonging to all but finitely
many terms. The limsup consists of points belonging to infinitely many terms.

Along a nontrivial filter, taking the indicator with a fixed nonnegative value
commutes with both set liminf and set limsup. The corresponding function limits
are taken pointwise in a conditionally complete lattice with zero.
-/

namespace ReasLib

universe u

open Filter

/-- A point belongs to the limes inferior of a sequence of sets if and only if it belongs to
every set from some cutoff index onward. -/
public theorem mem_liminf_atTop_iff {Ω : Type u} {A : ℕ → Set Ω} {x : Ω} :
    x ∈ liminf A atTop ↔ ∃ n : ℕ, ∀ m ≥ n, x ∈ A m :=
  Filter.mem_liminf_iff_eventually_mem.trans Filter.eventually_atTop

/-- A point belongs to the limes superior of a sequence of sets if and only if every tail
contains a set containing the point. -/
public theorem mem_limsup_atTop_iff {Ω : Type u} {A : ℕ → Set Ω} {x : Ω} :
    x ∈ limsup A atTop ↔ ∀ n : ℕ, ∃ m ≥ n, x ∈ A m :=
  Filter.mem_limsup_iff_frequently_mem.trans Filter.frequently_atTop

/-- The set-theoretic liminf of a sequence consists of the points omitted at only finitely many
indices. -/
public theorem liminf_atTop_eq_setOf_finite_notMem {Ω : Type u} (A : ℕ → Set Ω) :
    liminf A atTop = {x : Ω | {n : ℕ | x ∉ A n}.Finite} := by
  simpa only [Nat.cofinite_eq_atTop] using (Filter.cofinite.liminf_set_eq (s := A))

/-- The set-theoretic limsup of a sequence consists of the points belonging to infinitely many
terms of the sequence. -/
public theorem limsup_atTop_eq_setOf_infinite_mem {Ω : Type u} (A : ℕ → Set Ω) :
    limsup A atTop = {x : Ω | {n : ℕ | x ∈ A n}.Infinite} := by
  simpa only [Nat.cofinite_eq_atTop] using (Filter.cofinite.limsup_set_eq (s := A))

/-- Along a nontrivial filter, the indicator of the set-theoretic liminf with nonnegative value
`c` is the pointwise liminf of the indicators with value `c` in a conditionally complete
lattice with zero. -/
public theorem indicator_liminf_const {ι Ω R : Type*} [ConditionallyCompleteLattice R] [Zero R]
    (F : Filter ι) [F.NeBot] (c : R) (hc : 0 ≤ c) (A : ι → Set Ω) :
    (liminf A F).indicator (fun _ => c) =
      fun x => liminf (fun i => (A i).indicator (fun _ => c) x) F := by
  classical
  funext x
  by_cases hx : x ∈ liminf A F
  · rw [Set.indicator_of_mem hx]
    have hmem := Filter.mem_liminf_iff_eventually_mem.mp hx
    have hconst : ∀ᶠ i in F, (A i).indicator (fun _ => c) x = c :=
      hmem.mono fun _ hi => Set.indicator_of_mem hi _
    exact ((Filter.liminf_congr hconst).trans (Filter.liminf_const c)).symm
  · rw [Set.indicator_of_notMem hx]
    have homit : ∃ᶠ i in F, x ∉ A i :=
      Filter.not_eventually.mp fun h => hx (Filter.mem_liminf_iff_eventually_mem.mpr h)
    have hfreq : ∃ᶠ i in F, (A i).indicator (fun _ => c) x ≤ 0 :=
      homit.mono fun _ hi => (Set.indicator_of_notMem hi (fun _ => c)).le
    have hnonneg : ∀ᶠ i in F, 0 ≤ (A i).indicator (fun _ => c) x :=
      Filter.Eventually.of_forall fun i => by
        by_cases hi : x ∈ A i <;> simp [hi, hc]
    have hupp : ∀ᶠ i in F, (A i).indicator (fun _ => c) x ≤ c :=
      Filter.Eventually.of_forall fun i => by
        by_cases hi : x ∈ A i <;> simp [hi, hc]
    exact le_antisymm
      (Filter.le_liminf_of_le
        (Filter.isBoundedUnder_of_eventually_le hupp).isCoboundedUnder_ge hnonneg)
      (Filter.liminf_le_of_frequently_le hfreq (Filter.isBoundedUnder_of_eventually_ge hnonneg))

/-- Along a nontrivial filter, the indicator of the set-theoretic limsup with nonnegative value
`c` is the pointwise limsup of the indicators with value `c` in a conditionally complete
lattice with zero. -/
public theorem indicator_limsup_const {ι Ω R : Type*} [ConditionallyCompleteLattice R] [Zero R]
    (F : Filter ι) [F.NeBot] (c : R) (hc : 0 ≤ c) (A : ι → Set Ω) :
    (limsup A F).indicator (fun _ => c) =
      fun x => limsup (fun i => (A i).indicator (fun _ => c) x) F := by
  classical
  funext x
  by_cases hx : x ∈ limsup A F
  · rw [Set.indicator_of_mem hx]
    have hmem := Filter.mem_limsup_iff_frequently_mem.mp hx
    have hfreq : ∃ᶠ i in F, c ≤ (A i).indicator (fun _ => c) x :=
      hmem.mono fun _ hi => (Set.indicator_of_mem hi (fun _ => c)).symm.le
    have hnonneg : ∀ᶠ i in F, 0 ≤ (A i).indicator (fun _ => c) x :=
      Filter.Eventually.of_forall fun i => by
        by_cases hi : x ∈ A i <;> simp [hi, hc]
    have hupp : ∀ᶠ i in F, (A i).indicator (fun _ => c) x ≤ c :=
      Filter.Eventually.of_forall fun i => by
        by_cases hi : x ∈ A i <;> simp [hi, hc]
    exact le_antisymm
      (Filter.le_limsup_of_frequently_le hfreq (Filter.isBoundedUnder_of_eventually_le hupp))
      (Filter.limsup_le_of_le
        (Filter.isBoundedUnder_of_eventually_ge hnonneg).isCoboundedUnder_le hupp)
  · rw [Set.indicator_of_notMem hx]
    have homit : ∀ᶠ i in F, x ∉ A i :=
      Filter.not_frequently.mp fun h => hx (Filter.mem_limsup_iff_frequently_mem.mpr h)
    have hconst : ∀ᶠ i in F, (A i).indicator (fun _ => c) x = 0 :=
      homit.mono fun _ hi => Set.indicator_of_notMem hi _
    exact ((Filter.limsup_congr hconst).trans (Filter.limsup_const 0)).symm

end ReasLib
