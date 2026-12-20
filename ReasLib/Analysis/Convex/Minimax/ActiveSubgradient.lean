/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Order.SaddlePoint
public import ReasLib.Analysis.Convex.ClosedWithTopFunction.Supremum
public import ReasLib.Analysis.Convex.Subdifferential.WithTop
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith

/-!
# Minimax from active subgradients

Consider a real objective given on a feasible set by the upper envelope of
a kernel with values in `WithTop ℝ`. At a feasible point, a convex combination
of relative subgradients of active slices that is orthogonal to all feasible
displacements gives a lower bound on the weighted slice. An admissible
parameter whose slice dominates this weighted slice gives a saddle point.
In particular, concavity of the kernel in its parameter gives minimax equality
under the stated active-subgradient representation at a minimizer.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 3.
-/

public section

open scoped BigOperators

namespace ReasLib.Analysis.Convex

universe u v w

variable {X : Type u} {U : Type v} {ι : Type w}
variable [Fintype ι] [SeminormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Suppose the real value `f xStar` agrees with the `WithTop ℝ` upper envelope of the
kernel `Ψ` over `S` at a feasible point `xStar`. A simplex-weighted sum of relative
subgradients of active slices that is orthogonal to every feasible displacement from
`xStar` gives a lower bound of `f xStar` on the weighted slice. If an admissible
parameter `uBar` dominates that weighted slice on `P`, then `(xStar, uBar)` is a saddle
point with value `f xStar`. -/
theorem saddle_value_of_active_subgradients
    {P : Set X} {S : Set U} {Ψ : X → U → ℝ} {f : X → ℝ}
    {xStar gStar : X} (hxStar : xStar ∈ P)
    (hf_eq : (f xStar : WithTop ℝ) =
      pointwiseSupremumOn S (fun x u ↦ (Ψ x u : WithTop ℝ)) xStar)
    (horth : ∀ ⦃x : X⦄, x ∈ P → inner ℝ gStar (x - xStar) = 0)
    (weights : Convexity.StdSimplex ℝ ι)
    (u : ι → U) (g : ι → X)
    (hu_active : ∀ i : ι, u i ∈ pointwiseSupremumOnActiveIndices S
      (fun x u ↦ (Ψ x u : WithTop ℝ)) xStar)
    (hg_mem : ∀ i : ι, g i ∈ subdifferentialWithin P (fun x ↦ Ψ x (u i)) xStar)
    (hgStar_repr : gStar = ∑ i, weights.weights i • g i)
    {uBar : U} (hu_bar_mem : uBar ∈ S)
    (hbar_domination : ∀ ⦃x : X⦄, x ∈ P →
      (∑ i, weights.weights i * Ψ x (u i)) ≤ Ψ x uBar) :
    Ψ xStar uBar = f xStar ∧ IsSaddlePointOn P S Ψ xStar uBar := by
  have hweights_total : ∑ i, weights.weights i = 1 := by
    rw [← Finsupp.sum_fintype weights.weights (fun _ r ↦ r) (fun _ ↦ rfl)]
    exact weights.total
  -- Active slices realize the upper-envelope value at `xStar`.
  have hactive_value (i : ι) : Ψ xStar (u i) = f xStar :=
    WithTop.coe_injective
      ((mem_pointwiseSupremumOnActiveIndices_iff.mp (hu_active i)).2.trans hf_eq.symm)
  -- Every feasible slice value at `xStar` lies below the objective value.
  have hslice_le_objective {u0 : U} (hu0 : u0 ∈ S) : Ψ xStar u0 ≤ f xStar := by
    have hle : (Ψ xStar u0 : WithTop ℝ) ≤
        pointwiseSupremumOn S (fun x u ↦ (Ψ x u : WithTop ℝ)) xStar :=
      ClosedConvexOn.slice_le_pointwiseSupremumOn (φ := fun x u ↦ (Ψ x u : WithTop ℝ)) hu0
    rw [← hf_eq] at hle
    exact WithTop.coe_le_coe.mp hle
  have hactive_sum : ∑ i, weights.weights i * Ψ xStar (u i) = f xStar := by
    simp_rw [hactive_value, ← Finset.sum_mul, hweights_total, one_mul]
  -- The weighted support gaps sum to a nonnegative quantity by orthogonality.
  have hobjective_le_slice {x : X} (hx : x ∈ P) : f xStar ≤ Ψ x uBar := by
    have hweighted_gap :
        ∑ i, weights.weights i * inner ℝ (g i) (x - xStar) ≤
          ∑ i, weights.weights i * (Ψ x (u i) - Ψ xStar (u i)) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hminorant := (mem_subdifferentialWithin_iff.mp (hg_mem i)).2 hx
      exact mul_le_mul_of_nonneg_left (by linarith) (weights.nonneg i)
    have horth_sum : ∑ i, weights.weights i * inner ℝ (g i) (x - xStar) = 0 := by
      calc
        _ = inner ℝ (∑ i, weights.weights i • g i) (x - xStar) := by
          rw [sum_inner]
          simp only [real_inner_smul_left]
        _ = inner ℝ gStar (x - xStar) := by rw [← hgStar_repr]
        _ = 0 := horth hx
    simp_rw [horth_sum, mul_sub, Finset.sum_sub_distrib, hactive_sum] at hweighted_gap
    exact (sub_nonneg.mp hweighted_gap).trans (hbar_domination hx)
  refine ⟨(hslice_le_objective hu_bar_mem).antisymm (hobjective_le_slice hxStar), ?_⟩
  intro x hx u0 hu0
  exact (hslice_le_objective hu0).trans (hobjective_le_slice hx)

/-- Let `xStar` minimize a real objective `f` on `P` whose `WithTop ℝ` lift agrees there
with the upper envelope of the kernel `Ψ` over `S`. Suppose a relative subgradient
`gStar` of `f` at `xStar` is orthogonal to every feasible displacement and is a
simplex-weighted sum of relative subgradients of active slices at `xStar`. If a
parameter in `S` dominates the weighted slice on all of `P`, then there is a
parameter in `S` forming a saddle point with `xStar`. -/
theorem exists_saddle_of_active_subgradients
    {P : Set X} {S : Set U} {Ψ : X → U → ℝ} {f : X → ℝ}
    {xStar gStar : X}
    (hf_eq :
      ∀ ⦃x : X⦄, x ∈ P →
        (f x : WithTop ℝ) = pointwiseSupremumOn S (fun x' u ↦ (Ψ x' u : WithTop ℝ)) x)
    (hxStar_min : IsMinOn f P xStar)
    (hgStar_mem : gStar ∈ subdifferentialWithin P f xStar)
    (horth : ∀ ⦃x : X⦄, x ∈ P → inner ℝ gStar (x - xStar) = 0)
    (weights : Convexity.StdSimplex ℝ ι)
    (u : ι → U) (g : ι → X)
    (hu_active :
      ∀ i : ι,
        u i ∈ pointwiseSupremumOnActiveIndices S
          (fun x u ↦ (Ψ x u : WithTop ℝ)) xStar)
    (hg_mem :
      ∀ i : ι, g i ∈ subdifferentialWithin P (fun x ↦ Ψ x (u i)) xStar)
    (hgStar_repr : gStar = ∑ i, weights.weights i • g i)
    (haggregate :
      ∃ uBar ∈ S,
        ∀ ⦃x : X⦄, x ∈ P →
          ∑ i, weights.weights i * Ψ x (u i) ≤ Ψ x uBar) :
    ∃ uBar ∈ S, IsSaddlePointOn P S Ψ xStar uBar := by
  have hxStar := (mem_subdifferentialWithin_iff.mp hgStar_mem).1
  obtain ⟨uBar, huBar, huBar_dom⟩ := haggregate
  exact ⟨uBar, huBar, (saddle_value_of_active_subgradients hxStar (hf_eq hxStar)
    horth weights u g hu_active hg_mem hgStar_repr huBar huBar_dom).2⟩

variable [AddCommGroup U] [Module ℝ U]

/-- The infimum of a real objective `f` on `P` equals the supremum over `S` of the
lower slice infima of `Ψ` when the lift of `f` to `WithTop ℝ` agrees on `P` with
the upper envelope of `Ψ` over `S`. At a minimizer `xStar`, the relative subgradient
`gStar` is orthogonal to all feasible displacements and is a simplex-weighted sum of
relative subgradients of active slices. Each admissible slice is bounded below on
`P`, and the center of mass of the active parameters belongs to `S` and gives a
slice dominating their weighted sum on `P`. -/
theorem minimax_eq_of_active_subgradients
    {P : Set X} {S : Set U} {Ψ : X → U → ℝ} {f : X → ℝ}
    {xStar gStar : X}
    (hf_eq :
      ∀ ⦃x : X⦄, x ∈ P →
        (f x : WithTop ℝ) = pointwiseSupremumOn S (fun x' u ↦ (Ψ x' u : WithTop ℝ)) x)
    (hxStar_min : IsMinOn f P xStar)
    (hgStar_mem : gStar ∈ subdifferentialWithin P f xStar)
    (horth : ∀ ⦃x : X⦄, x ∈ P → inner ℝ gStar (x - xStar) = 0)
    (weights : Convexity.StdSimplex ℝ ι)
    (u : ι → U) (g : ι → X)
    (hu_active :
      ∀ i : ι,
        u i ∈ pointwiseSupremumOnActiveIndices S
          (fun x u ↦ (Ψ x u : WithTop ℝ)) xStar)
    (hg_mem :
      ∀ i : ι, g i ∈ subdifferentialWithin P (fun x ↦ Ψ x (u i)) xStar)
    (hgStar_repr : gStar = ∑ i, weights.weights i • g i)
    (hΨ_bddBelow :
      ∀ ⦃u : U⦄, u ∈ S → BddBelow ((fun x ↦ Ψ x u) '' P))
    (hu_bar_mem :
      (Finset.univ).centerMass weights.weights u ∈ S)
    (hbar_domination :
      ∀ ⦃x : X⦄, x ∈ P →
        (∑ i, weights.weights i * Ψ x (u i)) ≤
          Ψ x ((Finset.univ).centerMass weights.weights u)) :
    sInf (f '' P) =
      sSup ((fun u ↦ sInf ((fun x ↦ Ψ x u) '' P)) '' S) := by
  -- Relative subgradient membership supplies feasibility of the primal minimizer.
  have hxStar := (mem_subdifferentialWithin_iff.mp hgStar_mem).1
  let uBar : U := Finset.univ.centerMass weights.weights u
  obtain ⟨hvalue, hsaddle⟩ := saddle_value_of_active_subgradients
    hxStar (hf_eq hxStar) horth weights u g hu_active hg_mem hgStar_repr hu_bar_mem hbar_domination
  have hprimal : sInf (f '' P) = f xStar :=
    (IsMinOn.isGLB hxStar hxStar_min).csInf_eq ⟨f xStar, xStar, hxStar, rfl⟩
  -- Saddlehood makes the barycenter value the minimum of its slice.
  have hbarycenter : sInf ((fun x ↦ Ψ x uBar) '' P) = Ψ xStar uBar := by
    have hleast : IsLeast ((fun x ↦ Ψ x uBar) '' P) (Ψ xStar uBar) := by
      refine ⟨⟨xStar, hxStar, rfl⟩, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact hsaddle x hx uBar hu_bar_mem
    exact hleast.csInf_eq
  -- Each lower slice infimum is bounded above by its value at the primal minimizer.
  have hgreatest : IsGreatest ((fun u ↦ sInf ((fun x ↦ Ψ x u) '' P)) '' S) (f xStar) := by
    refine ⟨⟨uBar, hu_bar_mem, hbarycenter.trans hvalue⟩, ?_⟩
    rintro _ ⟨u0, hu0, rfl⟩
    calc
      sInf ((fun x ↦ Ψ x u0) '' P) ≤ Ψ xStar u0 :=
        csInf_le (hΨ_bddBelow hu0) ⟨xStar, hxStar, rfl⟩
      _ ≤ Ψ xStar uBar := hsaddle xStar hxStar u0 hu0
      _ = f xStar := hvalue
  exact hprimal.trans hgreatest.csSup_eq.symm

end ReasLib.Analysis.Convex
