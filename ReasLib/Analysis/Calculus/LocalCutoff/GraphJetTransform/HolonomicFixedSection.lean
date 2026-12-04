/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import ReasLib.Analysis.Calculus.LocalCutoff.GraphJetTransform.HolonomicTopSection
public import ReasLib.Analysis.Calculus.LocalCutoff.GraphJetRealization
public import ReasLib.Analysis.Calculus.LocalCutoff.GraphJetTransform.UniformLimit

public section

open Filter
open scoped Topology

universe u v

namespace LocalCutoff.GraphTransform

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-!
This file provides the interface between a limiting top Taylor section and the
finite-smoothness bootstrap.  The graph-transform file constructs the section;
the present lemmas record the two reusable consequences needed by that
construction.
-/

/-- A continuous top section satisfying the predecessor Taylor derivative
equation agrees pointwise with the corresponding next iterated derivative.
-/
theorem topSection_eq_iteratedFDeriv_of_derivative
    {r : ℕ} {ζ : ℝ → X}
    (hr : 1 ≤ r)
    (hprev : ContDiff ℝ (r - 1) ζ)
    (a : ℝ → (ℝ [×(r - 1 + 1)]→L[ℝ] X))
    (ha : Continuous a)
    (hderiv : ∀ u, HasFDerivAt
      (fun y ↦ (ftaylorSeries ℝ ζ y) (r - 1))
      ((a u).curryLeft) u) :
    ∀ u, a u = iteratedFDeriv ℝ (r - 1 + 1) ζ u := by
  have hreg : ContDiff ℝ r ζ :=
    contDiff_succ_of_holonomic_topSection hr hprev a ha hderiv
  have hseries : HasFTaylorSeriesUpTo r ζ (ftaylorSeries ℝ ζ) :=
    hreg.ftaylorSeries
  intro u
  have hlt : r - 1 < r := by omega
  have hlt_enat : ((r - 1 : ℕ) : WithTop ENat) < (r : WithTop ENat) := by
    exact_mod_cast hlt
  have hcanonical := (hseries.fderiv (r - 1) hlt_enat u).fderiv
  have hgiven := (hderiv u).fderiv
  have hcurry : (a u).curryLeft =
      ((ftaylorSeries ℝ ζ u) ((r - 1) + 1)).curryLeft :=
    hgiven.symm.trans hcanonical
  exact (continuousMultilinearCurryLeftEquiv ℝ
    (fun _ : Fin (r - 1 + 1) ↦ ℝ) X).injective hcurry

/-- A continuous top section satisfying the predecessor Taylor derivative
equation upgrades the curve to the next smoothness order and identifies the
section with the corresponding next iterated derivative. -/
theorem contDiff_succ_and_topSection_eq_iteratedFDeriv
    {r : ℕ} {ζ : ℝ → X}
    (hr : 1 ≤ r)
    (hprev : ContDiff ℝ (r - 1) ζ)
    (a : ℝ → (ℝ [×(r - 1 + 1)]→L[ℝ] X))
    (ha : Continuous a)
    (hderiv : ∀ u, HasFDerivAt
      (fun y ↦ (ftaylorSeries ℝ ζ y) (r - 1))
      ((a u).curryLeft) u) :
    ContDiff ℝ r ζ ∧ ∀ u, a u = iteratedFDeriv ℝ (r - 1 + 1) ζ u := by
  constructor
  · exact contDiff_succ_of_holonomic_topSection hr hprev a ha hderiv
  · exact topSection_eq_iteratedFDeriv_of_derivative hr hprev a ha hderiv

/-- A bounded continuous top Taylor section whose left curry differentiates the
canonical predecessor Taylor coefficient at every point. -/
structure BoundedHolonomicFixedSection
    {r : ℕ} (ζ : ℝ → X) where
  value : BoundedContinuousFunction ℝ ((ℝ [×(r - 1 + 1)]→L[ℝ] X))
  derivative : ∀ u, HasFDerivAt
    (fun y ↦ (ftaylorSeries ℝ ζ y) (r - 1))
    ((value u).curryLeft) u

/-- A continuous top Taylor section with a uniform pairwise distance bound and
the predecessor derivative equation defines a bounded holonomic fixed section. -/
@[expose] noncomputable def BoundedHolonomicFixedSection.ofContinuousMap
    {r : ℕ} {ζ : ℝ → X}
    (a : ContinuousMap ℝ (ℝ [×(r - 1 + 1)]→L[ℝ] X))
    (bound : ℝ) (hbound : ∀ x y, dist (a x) (a y) ≤ bound)
    (hderiv : ∀ u, HasFDerivAt
      (fun y ↦ (ftaylorSeries ℝ ζ y) (r - 1)) ((a u).curryLeft) u) :
    BoundedHolonomicFixedSection (r := r) ζ where
  value := BoundedContinuousFunction.mkOfBound a bound hbound
  derivative := hderiv

/-- The bounded holonomic fixed section built from a continuous map agrees with
that map at every point. -/
theorem BoundedHolonomicFixedSection.ofContinuousMap_apply
    {r : ℕ} {ζ : ℝ → X}
    (a : ContinuousMap ℝ (ℝ [×(r - 1 + 1)]→L[ℝ] X))
    (bound : ℝ) (hbound : ∀ x y, dist (a x) (a y) ≤ bound)
    (hderiv : ∀ u, HasFDerivAt
      (fun y ↦ (ftaylorSeries ℝ ζ y) (r - 1)) ((a u).curryLeft) u)
    (u : ℝ) :
    (BoundedHolonomicFixedSection.ofContinuousMap (r := r) (ζ := ζ)
      a bound hbound hderiv).value u = a u := rfl

/-- For positive order, a bounded holonomic fixed section upgrades predecessor
smoothness of the curve to smoothness at the next order. -/
theorem BoundedHolonomicFixedSection.contDiff_succ
    {r : ℕ} {ζ : ℝ → X}
    (certificate : BoundedHolonomicFixedSection (r := r) ζ)
    (hr : 1 ≤ r) (hprev : ContDiff ℝ (r - 1) ζ) :
    ContDiff ℝ r ζ := by
  exact LocalCutoff.GraphTransform.contDiff_succ_of_holonomic_topSection
    hr hprev certificate.value certificate.value.continuous certificate.derivative

/-- At positive order with predecessor smoothness, the bounded holonomic fixed
section agrees pointwise with the next iterated Fréchet derivative of the curve. -/
theorem BoundedHolonomicFixedSection.value_eq_iteratedFDeriv
    {r : ℕ} {ζ : ℝ → X}
    (certificate : BoundedHolonomicFixedSection (r := r) ζ)
    (hr : 1 ≤ r) (hprev : ContDiff ℝ (r - 1) ζ) :
    ∀ u, certificate.value u = iteratedFDeriv ℝ (r - 1 + 1) ζ u := by
  exact (LocalCutoff.GraphTransform.contDiff_succ_and_topSection_eq_iteratedFDeriv
    hr hprev certificate.value certificate.value.continuous certificate.derivative).2

/-- For positive order and a predecessor-smooth curve, a bounded holonomic fixed
section gives both successor smoothness and pointwise identification with the next
iterated Fréchet derivative. -/
theorem BoundedHolonomicFixedSection.contDiff_succ_and_value_eq_iteratedFDeriv
    {r : ℕ} {ζ : ℝ → X}
    (certificate : BoundedHolonomicFixedSection (r := r) ζ)
    (hr : 1 ≤ r) (hprev : ContDiff ℝ (r - 1) ζ) :
    ContDiff ℝ r ζ ∧
      ∀ u, certificate.value u = iteratedFDeriv ℝ (r - 1 + 1) ζ u := by
  exact LocalCutoff.GraphTransform.contDiff_succ_and_topSection_eq_iteratedFDeriv
    hr hprev certificate.value certificate.value.continuous certificate.derivative

end LocalCutoff.GraphTransform
