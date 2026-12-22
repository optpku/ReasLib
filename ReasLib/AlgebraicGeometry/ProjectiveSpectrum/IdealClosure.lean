/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Graded.Shift
public import ReasLib.Algebra.Module.Graded.NatToInt
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Map.ClosedImmersion
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Module.Associated
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections
public import ReasLib.RingTheory.GradedAlgebra.GeneratedBy
public import ReasLib.RingTheory.GradedAlgebra.PositiveGenerators
public import ReasLib.RingTheory.GradedAlgebra.Quotient
public import ReasLib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Noetherian.Defs

/-!
# Ideal closure on projective spectra

This module constructs the homogeneous ideal recovered from the closed projective subscheme
defined by a homogeneous ideal.  The construction uses the quotient projective-spectrum map and
global sections of pullbacks of the ambient associated shifts.
-/

@[expose] public section

open CategoryTheory
open scoped DirectSum

noncomputable section

universe u v

namespace AlgebraicGeometry

section Closure

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]
variable (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]

/-- The quotient homomorphism of a graded algebra by a homogeneous ideal. -/
noncomputable def projQuotientGradedHom (I : HomogeneousIdeal 𝒜) :
    𝒜 →+*ᵍ GradedAlgebra.Quotient.grading 𝒜 I.toIdeal where
  toRingHom := (Ideal.Quotient.mkₐ R I.toIdeal).toRingHom
  map_mem := fun ha ↦ GradedAlgebra.Quotient.mk_mem_grading 𝒜 I.toIdeal ha

/-- The morphism from the projective spectrum of a homogeneous quotient to the ambient
projective spectrum. -/
noncomputable def projQuotientMap (I : HomogeneousIdeal 𝒜) :
    -- Local instance justification (defeq pin): the result type must use the canonical
    -- homogeneous-quotient grading for definitional equality with the constructed Proj map.
    letI := GradedAlgebra.Quotient.gradedAlgebra 𝒜 I.toIdeal I.isHomogeneous
    Proj (GradedAlgebra.Quotient.grading 𝒜 I.toIdeal) ⟶ Proj 𝒜 :=
  -- Local instance justification (defeq pin): the quotient grading has this canonical
  -- decomposition, and the resulting projective spectrum must use that exact structure.
  letI := GradedAlgebra.Quotient.gradedAlgebra 𝒜 I.toIdeal I.isHomogeneous
  let ψ := projQuotientGradedHom 𝒜 I
  let hsurj : ∃ N : ℕ, ∀ d : ℕ, N ≤ d → Function.Surjective (ψ.gradedAddHom d) :=
    ⟨0, fun d _ ↦ GradedAlgebra.Quotient.componentMap_surjective 𝒜 I.toIdeal d⟩
  projMapOnTarget ψ (projMapMap ψ)
    (projMapDomain_eq_top_of_eventually_surjective hsurj)

/-- The saturation of a homogeneous ideal by powers of the irrelevant ideal. -/
noncomputable def projSaturation (I : HomogeneousIdeal 𝒜) : Ideal A :=
  ⨆ n : ℕ, I.toIdeal.colon
    (((HomogeneousIdeal.irrelevant 𝒜).toIdeal ^ n : Ideal A) : Set A)

/-- The degree-component saturation set `{x | 𝒜 n * x ⊆ I for some n}`. -/
def projDegreeOneSaturationSet (I : Ideal A) : Set A :=
  {x | ∃ n : ℕ, ∀ a : A, a ∈ 𝒜 n → a * x ∈ I}

/-- The degree-multiple closure, tested on each homogeneous component of an element.
For the degree-`i` component `xᵢ`, every product `b * xᵢ` of degree `n * d` must lie in
`I` for all sufficiently large `n`. On a homogeneous element this is the source condition
`(A * x)_(n*d) ⊆ I`; applying it componentwise also includes nonhomogeneous elements in
the graded closure. -/
def projDegreeMultipleClosureSet (I : Ideal A) (d : ℕ) : Set A :=
  {x | ∀ i : ℕ, ∀ᶠ n : ℕ in Filter.atTop, ∀ j : ℕ, j + i = n * d →
    ∀ b : A, b ∈ 𝒜 j → b * GradedRing.proj 𝒜 i x ∈ I}

end Closure

section IntegerGrading

variable {A : Type v} [CommRing A]
variable (𝒜 : ℕ → Submodule ℤ A) [GradedAlgebra 𝒜]

end IntegerGrading

end AlgebraicGeometry
