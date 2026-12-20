/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Absolutely bounded functions on real sets

The predicate `IsBoundedOnReal` asks for a uniform bound on the absolute values
of a real-valued function defined on a subtype of the reals. For two such functions
on a nonempty set, pointwise order gives the corresponding order for both the
suprema and the infima of their ranges.

## References

* Jiří Lebl, *Introduction to Real Analysis, Volume I*, Section 1.3.
-/

@[expose] public section

namespace ReasLib

/-- A real-valued function on a set, represented by its subtype domain, is
absolutely bounded when one real upper bound bounds every absolute value. -/
def IsBoundedOnReal (D : Set ℝ) (f : D → ℝ) : Prop :=
  ∃ M : ℝ, ∀ x : D, |f x| ≤ M

/-- Pointwise order between absolutely bounded real-valued functions on a
nonempty set induces order between the suprema and infima of their ranges. -/
lemma sup_inf_monotone_on_nonempty {D : Set ℝ} (hD : D.Nonempty) {f g : D → ℝ}
    (hf : IsBoundedOnReal D f) (hg : IsBoundedOnReal D g)
    (hfg : ∀ x : D, f x ≤ g x) :
    sSup (Set.range f) ≤ sSup (Set.range g) ∧
      sInf (Set.range f) ≤ sInf (Set.range g) := by
  classical
  obtain ⟨x0, hx0⟩ := hD
  obtain ⟨Mf, hMf⟩ := hf
  obtain ⟨Mg, hMg⟩ := hg
  have hne_f : (Set.range f).Nonempty :=
    ⟨f ⟨x0, hx0⟩, ⟨⟨x0, hx0⟩, rfl⟩⟩
  have hne_g : (Set.range g).Nonempty :=
    ⟨g ⟨x0, hx0⟩, ⟨⟨x0, hx0⟩, rfl⟩⟩
  have hBdd_g : BddAbove (Set.range g) := by
    refine ⟨Mg, ?_⟩
    intro y hy
    rcases hy with ⟨x, rfl⟩
    exact (abs_le.mp (hMg x)).2
  have hBdd_f : BddBelow (Set.range f) := by
    refine ⟨-Mf, ?_⟩
    intro y hy
    rcases hy with ⟨x, rfl⟩
    exact (abs_le.mp (hMf x)).1
  refine ⟨?_, ?_⟩
  · refine csSup_le hne_f ?_
    intro y hy
    rcases hy with ⟨x, rfl⟩
    have hx : g x ∈ Set.range g := ⟨x, rfl⟩
    exact (hfg x).trans (le_csSup hBdd_g hx)
  · refine le_csInf hne_g ?_
    intro y hy
    rcases hy with ⟨x, rfl⟩
    have hx : sInf (Set.range f) ≤ f x := csInf_le hBdd_f ⟨x, rfl⟩
    exact hx.trans (hfg x)

end ReasLib
