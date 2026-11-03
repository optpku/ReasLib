/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Homology.DoubleComplex.Filtration.GradedPieceHomology
public import ReasLib.CategoryTheory.Homology.DoubleComplex.Pages
public import ReasLib.CategoryTheory.Homology.SpectralSequence.PageOneRow
public import ReasLib.CategoryTheory.Filtration.Complex.SpectralSequence

/-!
# Initial Pages for the First Standard Double-Complex Filtration

For a spectral sequence explicitly associated to the first standard filtration, this file
identifies the first page with vertical homology, assembles the objectwise comparison into an
isomorphism of fixed-row cochain complexes, and identifies the second page with horizontal
homology of that complex.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {K : HomologicalComplex₂ C (up ℤ) (up ℤ)} [K.HasTotal (up ℤ)]

end HomologicalComplex₂
