/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.PolynomialSite.QuillenSpectralSequence
public import ReasLib.RingTheory.CotangentComplex.PolynomialSite.Homology
public import ReasLib.RingTheory.CotangentComplex.Surjective
public import ReasLib.CategoryTheory.Sites.CategoryHomology.SymmetricPower
public import ReasLib.CategoryTheory.Filtration.HomologicalComplex.EdgeMaps
public import ReasLib.CategoryTheory.Filtration.Complex.SpectralSequence.Association
public import ReasLib.CategoryTheory.Filtration.Complex.Convergence

/-!
# Low-degree terms of the Quillen spectral sequence

For a surjective commutative algebra map, the polynomial-site comparison, conormal and diagonal
identifications, and the edge maps in low degree form the standard five-term exact sequence.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.HomologicalComplex.Filtered
open Algebra
open CommAlgCat.Over.Polynomial.Site
open CategoryTheory.CategoryHomology
open CategoryTheory.FilteredComplex.Cohomology.Convergence
open scoped DerivedTensorChangeOfRings DerivedTensorWithAlgebra ZeroObject

noncomputable section

universe u

namespace Algebra.CotangentComplex.QuillenSpectralSequence

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable [HasColimitsOfShape (PolynomialSite A B)ᵒᵖ (ModuleCat.{u} B)]
variable [HasProjectiveResolutions ((PolynomialSite A B)ᵒᵖ ⥤ ModuleCat.{u} B)]

end Algebra.CotangentComplex.QuillenSpectralSequence
