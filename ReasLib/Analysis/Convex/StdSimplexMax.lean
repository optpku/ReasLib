/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Set.Finite.Lattice
public import ReasLib.Analysis.Convex.StandardSimplex

/-!
# Extrema of weighted sums on the standard simplex

A simplex-weighted average of finitely many real scores lies between their
minimum and maximum. A weight vector concentrated at an extremal index
attains each bound. The results include supremum and infimum formulas for
the weighted sums, and a finite maximum formula using `Finset.sup'`.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*,
  Chapter 6.
* Yurii Nesterov, *Smooth Minimization of Non-Smooth Functions*, Section 4.
-/

public section

open scoped BigOperators

namespace ReasLib.Analysis.Convex

/-- The maximum of a nonempty finite family of real scores equals the supremum of its
standard simplex weighted averages. -/
lemma sup'_eq_sSup_stdSimplex_weighted_sum
    {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f =
      sSup (Set.range fun u : Convexity.StdSimplex ℝ ι ↦ ∑ i, u.weights i * f i) := by
  classical
  let S : Set ℝ := Set.range fun u : Convexity.StdSimplex ℝ ι ↦ ∑ i, u.weights i * f i
  have hS_nonempty : S.Nonempty := by
    let i0 : ι := Classical.choice ‹Nonempty ι›
    refine ⟨f i0, ?_⟩
    refine ⟨Convexity.StdSimplex.single (R := ℝ) i0, ?_⟩
    simpa [dotProduct, Finsupp.single_eq_pi_single] using
      (single_dotProduct (v := f) (x := (1 : ℝ)) (i := i0))
  have hS_bdd : BddAbove S := by
    refine ⟨Finset.univ.sup' Finset.univ_nonempty f, ?_⟩
    rintro y ⟨u, rfl⟩
    have hpointwise :
        ∀ i : ι, u.weights i * f i ≤
          u.weights i * Finset.univ.sup' Finset.univ_nonempty f := by
      intro i
      exact
        mul_le_mul_of_nonneg_left
          (Finset.le_sup' f (Finset.mem_univ i))
          (u.nonneg i)
    calc
      ∑ i, u.weights i * f i ≤
          ∑ i, u.weights i * Finset.univ.sup' Finset.univ_nonempty f := by
            exact Finset.sum_le_sum fun i _ ↦ hpointwise i
      _ = (∑ i, u.weights i) * Finset.univ.sup' Finset.univ_nonempty f := by
            rw [Finset.sum_mul]
      _ = Finset.univ.sup' Finset.univ_nonempty f := by
            have htotal : ∑ i, u.weights i = 1 := by
              simpa [Finsupp.sum_fintype] using u.total
            simp [htotal]
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro i hi
    refine le_csSup hS_bdd ?_
    refine ⟨Convexity.StdSimplex.single (R := ℝ) i, ?_⟩
    simpa [dotProduct, Finsupp.single_eq_pi_single] using
      (single_dotProduct (v := f) (x := (1 : ℝ)) (i := i))
  · refine csSup_le hS_nonempty ?_
    rintro y ⟨u, rfl⟩
    have hpointwise :
        ∀ i : ι, u.weights i * f i ≤
          u.weights i * Finset.univ.sup' Finset.univ_nonempty f := by
      intro i
      exact
        mul_le_mul_of_nonneg_left
          (Finset.le_sup' f (Finset.mem_univ i))
          (u.nonneg i)
    calc
      ∑ i, u.weights i * f i ≤
          ∑ i, u.weights i * Finset.univ.sup' Finset.univ_nonempty f := by
            exact Finset.sum_le_sum fun i _ ↦ hpointwise i
      _ = (∑ i, u.weights i) * Finset.univ.sup' Finset.univ_nonempty f := by
            rw [Finset.sum_mul]
      _ = Finset.univ.sup' Finset.univ_nonempty f := by
            have htotal : ∑ i, u.weights i = 1 := by
              simpa [Finsupp.sum_fintype] using u.total
            simp [htotal]

/-- Any linear functional value on the standard simplex is bounded above by the
supremum of its coefficients. -/
theorem weighted_sum_le_sSup_range {ι : Type*} [Fintype ι] (r : ι → ℝ) :
    ∀ u ∈ standardSimplex ℝ ι, ∑ i, r i * u i ≤ sSup (Set.range r) := by
  intro u hu
  let S := Set.range r
  have hS_bdd : BddAbove S := (Set.finite_range r).bddAbove
  have hcoeff : ∀ i, r i ≤ sSup S := fun i =>
    le_csSup hS_bdd ⟨i, rfl⟩
  have hle : ∑ i, r i * u i ≤ ∑ i, sSup S * u i := by
    refine Finset.sum_le_sum ?_
    intro i hi
    exact mul_le_mul_of_nonneg_right (hcoeff i) (hu.1 i)
  have hsum : ∑ i, sSup S * u i = sSup S := by
    calc
      ∑ i, sSup S * u i = sSup S * ∑ i, u i := by
        symm
        simpa using
          (Finset.mul_sum (s := (Finset.univ : Finset ι)) (a := sSup S)
            (f := fun i => u i))
      _ = sSup S := by
        simp [hu.2]
  exact hle.trans_eq hsum

/-- The supremum of a linear functional over the standard simplex equals the supremum
of its coefficients. -/
theorem sSup_stdSimplex_weighted_sum {ι : Type*} [Fintype ι] (r : ι → ℝ) :
    sSup ((fun u : ι → ℝ => ∑ i, r i * u i) '' standardSimplex ℝ ι) =
      sSup (Set.range r) := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h =>
    simp [standardSimplex_of_isEmpty_index, Set.range_eq_empty]
  | inr h =>
    let S := (fun u : ι → ℝ => ∑ i, r i * u i) '' standardSimplex ℝ ι
    have hvertex (i : ι) : r i ∈ S := by
      refine ⟨fun j => if i = j then 1 else 0, ite_eq_mem_standardSimplex ℝ i, ?_⟩
      simp [mul_ite]
    obtain ⟨i⟩ := h
    have hS_ne : S.Nonempty := ⟨r i, hvertex i⟩
    have hr_ne : (Set.range r).Nonempty := ⟨r i, ⟨i, rfl⟩⟩
    have hS_bdd : BddAbove S := by
      refine ⟨sSup (Set.range r), ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      exact weighted_sum_le_sSup_range r u hu
    apply le_antisymm
    · refine csSup_le hS_ne ?_
      rintro _ ⟨u, hu, rfl⟩
      exact weighted_sum_le_sSup_range r u hu
    · refine csSup_le hr_ne ?_
      rintro _ ⟨i, rfl⟩
      exact le_csSup hS_bdd (hvertex i)

/-- Any linear functional value on the standard simplex is bounded below by the
infimum of its coefficients. -/
theorem sInf_range_le_weighted_sum {ι : Type*} [Fintype ι] (r : ι → ℝ) :
    ∀ u ∈ standardSimplex ℝ ι, sInf (Set.range r) ≤ ∑ i, r i * u i := by
  intro u hu
  let S := Set.range r
  have hS_bdd : BddBelow S := (Set.finite_range r).bddBelow
  have hcoeff : ∀ i, sInf S ≤ r i := fun i =>
    csInf_le hS_bdd ⟨i, rfl⟩
  have hle : ∑ i, sInf S * u i ≤ ∑ i, r i * u i := by
    refine Finset.sum_le_sum ?_
    intro i hi
    exact mul_le_mul_of_nonneg_right (hcoeff i) (hu.1 i)
  have hsum : ∑ i, sInf S * u i = sInf S := by
    calc
      ∑ i, sInf S * u i = sInf S * ∑ i, u i := by
        symm
        simpa using
          (Finset.mul_sum (s := (Finset.univ : Finset ι)) (a := sInf S)
            (f := fun i => u i))
      _ = sInf S := by
        simp [hu.2]
  calc
    sInf S = ∑ i, sInf S * u i := hsum.symm
    _ ≤ ∑ i, r i * u i := hle

/-- The infimum of a linear functional over the standard simplex equals the infimum
of its coefficients. -/
theorem sInf_stdSimplex_weighted_sum {ι : Type*} [Fintype ι] (r : ι → ℝ) :
    sInf ((fun u : ι → ℝ => ∑ i, r i * u i) '' standardSimplex ℝ ι) =
      sInf (Set.range r) := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h =>
    simp [standardSimplex_of_isEmpty_index, Set.range_eq_empty]
  | inr h =>
    let S := (fun u : ι → ℝ => ∑ i, r i * u i) '' standardSimplex ℝ ι
    have hvertex (i : ι) : r i ∈ S := by
      refine ⟨fun j => if i = j then 1 else 0, ite_eq_mem_standardSimplex ℝ i, ?_⟩
      simp [mul_ite]
    obtain ⟨i⟩ := h
    have hS_ne : S.Nonempty := ⟨r i, hvertex i⟩
    have hr_ne : (Set.range r).Nonempty := ⟨r i, ⟨i, rfl⟩⟩
    have hS_bdd : BddBelow S := by
      refine ⟨sInf (Set.range r), ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      exact sInf_range_le_weighted_sum r u hu
    apply le_antisymm
    · refine le_csInf hr_ne ?_
      rintro _ ⟨i, rfl⟩
      exact csInf_le hS_bdd (hvertex i)
    · refine le_csInf hS_ne ?_
      rintro _ ⟨u, hu, rfl⟩
      exact sInf_range_le_weighted_sum r u hu

end ReasLib.Analysis.Convex
