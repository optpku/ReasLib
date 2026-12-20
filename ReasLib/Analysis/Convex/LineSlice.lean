/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Closed convex subsets of the line and infima along lines

A closed convex subset of the real line is empty, a closed bounded interval
(possibly a singleton), a closed ray, or the whole line. A function with values
in a complete linear order attains its global infimum if it is lower
semicontinuous on a nonempty compact set and takes the top value outside it.

Reversing the direction of an affine line preserves the infimum of the
restriction to that line. `HasLinewiseInfimumAttainment` requires attainment on
every nondegenerate affine line. For a fixed line, attainment is equivalent
under real scalar and single-coordinate parametrizations.
-/

public section

/-- Every closed convex subset of the real line is empty, a closed bounded interval,
a closed ray, or the whole line. -/
theorem IsClosed.real_interval_cases_of_convex {T : Set ℝ} (hclosed : IsClosed T)
    (hconv : Convex ℝ T) :
    T = ∅ ∨ T = Set.Icc (sInf T) (sSup T) ∨ T = Set.Ici (sInf T) ∨
      T = Set.Iic (sSup T) ∨ T = Set.univ := by
  have hTpre : IsPreconnected T := hconv.isPreconnected
  by_cases hTempty : T = ∅
  · exact Or.inl hTempty
  · have hTne : T.Nonempty := Set.nonempty_iff_ne_empty.mpr hTempty
    by_cases hBelow : BddBelow T <;> by_cases hAbove : BddAbove T
    · -- A nonempty bounded closed convex subset of `ℝ` is a closed interval.
      exact
        Or.inr (Or.inl
          (eq_Icc_csInf_csSup_of_connected_bdd_closed
            ⟨hTne, hTpre⟩ hBelow hAbove hclosed))
    · have hsInfMem : sInf T ∈ T := hclosed.csInf_mem hTne hBelow
      have hsubsetInterior : Set.Ioi (sInf T) ⊆ T := hTpre.Ioi_csInf_subset hBelow hAbove
      have hsubsetLeft : T ⊆ Set.Ici (sInf T) := by
        intro s hs
        exact csInf_le hBelow hs
      have hsubsetRight : Set.Ici (sInf T) ⊆ T := by
        intro s hs
        have hsle : sInf T ≤ s := hs
        rcases eq_or_lt_of_le hsle with hseq | hslt
        · simpa [hseq] using hsInfMem
        · exact hsubsetInterior hslt
      -- If the slice is unbounded above but bounded below, it is a closed ray.
      exact
        Or.inr (Or.inr (Or.inl
          (Set.Subset.antisymm hsubsetLeft hsubsetRight)))
    · have hsSupMem : sSup T ∈ T := hclosed.csSup_mem hTne hAbove
      have hsubsetInterior : Set.Iio (sSup T) ⊆ T := hTpre.Iio_csSup_subset hBelow hAbove
      have hsubsetLeft : T ⊆ Set.Iic (sSup T) := by
        intro s hs
        exact le_csSup hAbove hs
      have hsubsetRight : Set.Iic (sSup T) ⊆ T := by
        intro s hs
        have hsle : s ≤ sSup T := hs
        rcases eq_or_lt_of_le hsle with hseq | hslt
        · simpa [hseq] using hsSupMem
        · exact hsubsetInterior hslt
      -- The symmetric case is a closed left ray.
      exact
        Or.inr (Or.inr (Or.inr (Or.inl
          (Set.Subset.antisymm hsubsetLeft hsubsetRight))))
    · -- If neither side is bounded, connectedness forces the whole line.
      exact Or.inr (Or.inr (Or.inr (Or.inr (hTpre.eq_univ_of_unbounded hBelow hAbove))))

/-- A lower semicontinuous function on a nonempty compact set attains its global
infimum when its values outside the set are all top. -/
theorem IsCompact.exists_eq_iInf_of_eq_top_off
    {α β : Type*} [TopologicalSpace α] [CompleteLinearOrder β]
    {C : Set α} {f : α → β} (hC : IsCompact C) (hne : C.Nonempty)
    (hlsc : LowerSemicontinuousOn f C) (hoff : ∀ y ∉ C, f y = ⊤) :
    ∃ x, f x = ⨅ y, f y := by
  obtain ⟨x, hx, hmin⟩ := hlsc.exists_isMinOn hne hC
  refine ⟨x, le_antisymm (le_iInf fun y => ?_) (iInf_le f x)⟩
  by_cases hy : y ∈ C
  · exact (isMinOn_iff.mp hmin) y hy
  · rw [hoff y hy]
    exact le_top

/-- Reversing the direction of an affine line leaves the infimum of its function values
unchanged by reparametrization with negation. -/
theorem iInf_line_neg_direction
    {E L : Type*} [AddCommGroup E] [Module ℝ E] [CompleteLattice L]
    (g : E → L) (x y : E) :
    (⨅ s : ℝ, g (x + s • (-y))) = ⨅ s : ℝ, g (x + s • y) := by
  exact (LinearEquiv.neg ℝ (M := ℝ)).toEquiv.iInf_congr fun s => by
    change g (x + (-s) • y) = g (x + s • (-y))
    rw [neg_smul, smul_neg]

namespace Function

/-- An objective has linewise infimum attainment if its restriction to every
nondegenerate real affine line attains its infimum. -/
@[expose] def HasLinewiseInfimumAttainment {E L : Type*}
    [AddCommGroup E] [Module ℝ E] [CompleteLattice L] (f : E → L) : Prop :=
  ∀ x y : E, y ≠ 0 →
    ∃ t : ℝ, f (x + t • y) = ⨅ s : ℝ, f (x + s • y)

private theorem const_finOne_eval_zero (u : Fin 1 → ℝ) :
    Function.const (Fin 1) (u 0) = u := by
  -- In dimension one, equality follows by checking the only coordinate.
  ext i
  have hi : i = 0 := Subsingleton.elim i 0
  simp [Function.const, hi]

private theorem iInf_line_finOne {E L : Type*} [AddCommGroup E] [Module ℝ E] [CompleteLattice L]
    (f : E → L) (x y : E) :
    (⨅ u : Fin 1 → ℝ, f (x + (u 0) • y)) = ⨅ s : ℝ, f (x + s • y) := by
  apply le_antisymm
  · exact le_iInf fun t =>
      iInf_le (fun u : Fin 1 → ℝ => f (x + (u 0) • y)) (Function.const (Fin 1) t)
  · exact le_iInf fun u => iInf_le (fun t : ℝ => f (x + t • y)) (u 0)

/-- Infimum attainment on a real affine line is equivalent to attainment when its
parameter is represented by the sole coordinate of a vector in `Fin 1 → ℝ`. -/
theorem line_attainment_iff_finOne {E L : Type*} [AddCommGroup E] [Module ℝ E] [CompleteLattice L]
    (f : E → L) (x y : E) :
    (∃ t : ℝ, f (x + t • y) = ⨅ s : ℝ, f (x + s • y)) ↔
      ∃ uBar : Fin 1 → ℝ,
        f (x + (uBar 0) • y) = ⨅ u : Fin 1 → ℝ, f (x + (u 0) • y) := by
  rw [iInf_line_finOne f x y]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨Function.const (Fin 1) t, ht⟩
  · rintro ⟨u, hu⟩
    rw [← const_finOne_eval_zero u] at hu
    exact ⟨u 0, hu⟩

end Function
