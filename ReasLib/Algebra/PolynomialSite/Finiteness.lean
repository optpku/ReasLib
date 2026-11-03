/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Noetherian.Defs
public import ReasLib.Algebra.PolynomialSite
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Colimit.Point

/-!
# Finite cohomology of derived lower shriek on the polynomial site

Over a Noetherian base and a finite-type target algebra, finiteness of a module-valued
presheaf on finite-type polynomial augmentations implies finiteness of every cohomology
module of its derived lower shriek.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite
open Algebra.PolynomialSite
open CommAlgCat.Over.Polynomial (ofMvPolynomial)
open scoped CategoryTheory

universe u q q'

namespace Algebra.PolynomialSite

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable [IsNoetherianRing A] [Algebra.FiniteType A B]
variable [HasColimitsOfShape (PolynomialSite A B)ᵒᵖ (ModuleCat.{u} B)]
variable [HasDerivedCategory.{q'} (ModuleCat.{u} B)]
variable [HasDerivedCategory.{q} ((PolynomialSite A B)ᵒᵖ ⥤ ModuleCat.{u} B)]

end Algebra.PolynomialSite
