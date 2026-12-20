/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Sober
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Rees.StrictTransform
public import ReasLib.RingTheory.ReesAlgebra.Grading.Zero

/-!
# Scheme-theoretic geometry of a Rees blowup

This module records the morphism from the projective spectrum of a Rees algebra
to the affine spectrum of its coefficient ring, together with its restriction
away from the center and the generic-point description of strict transforms.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Polynomial
open scoped AlgebraicGeometry

namespace AlgebraicGeometry.ReesProj

variable {A : Type u} [CommRing A]

/-- The open complement of the center in the base affine scheme. -/
def openAway (I : Ideal A) : (Spec (.of A)).Opens where
  carrier := (PrimeSpectrum.zeroLocus (I : Set A))ᶜ
  is_open' := (PrimeSpectrum.isClosed_zeroLocus (I : Set A)).isOpen_compl

/-- The carrier of the open complement is the complement of the center's zero locus. -/
theorem coe_openAway (I : Ideal A) :
    (openAway I : Set (Spec (.of A))) = (PrimeSpectrum.zeroLocus (I : Set A))ᶜ := rfl

/-- A base point lies in the open complement exactly when its prime avoids the center. -/
theorem mem_openAway_iff (I : Ideal A) (ξ : Spec (.of A)) :
    ξ ∈ openAway I ↔ ¬ I ≤ ξ.asIdeal := by
  exact not_congr (PrimeSpectrum.mem_zeroLocus ξ (I : Set A))

/-- For a generic point, avoiding the center is equivalent to the closed set not lying in it. -/
theorem genericPoint_mem_openAway_iff_not_subset (I : Ideal A)
    {Z : Set (Spec (.of A))} {ξ : Spec (.of A)} (hξ : IsGenericPoint ξ Z) :
    ξ ∈ openAway I ↔ ¬ Z ⊆ PrimeSpectrum.zeroLocus (I : Set A) := by
  exact not_congr (hξ.mem_closed_set_iff (PrimeSpectrum.isClosed_zeroLocus (I : Set A)))

/-- For a generic point, avoiding the center is equivalent to meeting the open complement. -/
theorem genericPoint_mem_openAway_iff_nonempty (I : Ideal A)
    {Z : Set (Spec (.of A))} {ξ : Spec (.of A)} (hξ : IsGenericPoint ξ Z) :
    ξ ∈ openAway I ↔ (Z ∩ openAway I).Nonempty := by
  exact hξ.mem_open_set_iff (openAway I).isOpen

/-- For a generic point, avoiding the center is equivalent to not belonging to its zero locus. -/
theorem genericPoint_mem_openAway_iff_not_mem_zeroLocus (I : Ideal A)
    {Z : Set (Spec (.of A))} {ξ : Spec (.of A)} (hξ : IsGenericPoint ξ Z) :
    ξ ∈ openAway I ↔ ξ ∉ PrimeSpectrum.zeroLocus (I : Set A) := Iff.rfl

end AlgebraicGeometry.ReesProj
