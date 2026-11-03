/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import ReasLib.CategoryTheory.Homology.SpectralSequence.Abutment
public import ReasLib.CategoryTheory.Homology.DoubleComplex.Filtration.GradedPieces
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.AlternatingCech.Comparison
public import ReasLib.CategoryTheory.Filtration.Complex.SpectralSequence.Construction
public import ReasLib.CategoryTheory.Homology.SpectralSequence.FirstQuadrant

/-!
# Alternating Čech comparison and cohomology

Canonical comparison from the alternating Čech complex of a surjective étale morphism
of algebraic spaces to derived global sections, and the associated first-quadrant
Ext spectral sequence.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open HomologicalComplex HomologicalComplex₂ Opposite ComplexShape
open CategoryTheory.CohomologicalSpectralSequence

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace
