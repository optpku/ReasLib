/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Adjunction
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Homology comparison for derived extension of scalars

The unit of the derived extension-restriction adjunction induces a canonical comparison from
extension of the homology of a derived complex to the homology of its derived scalar extension.
Composing this comparison with a map out of the derived scalar extension gives the corresponding
base-change map on homology.
-/

@[expose] public section

noncomputable section

open CategoryTheory ComplexShape
open scoped TensorProduct

universe u v

namespace CategoryTheory.ModuleCat

variable {R S : Type u} [CommRing R] [CommRing S]

/-- Derived restriction of scalars commutes canonically with homology. -/
@[stacks 0GMT "derived restriction commutes with homology"]
noncomputable def derivedRestrictionHomologyIso
    (σ : R →+* S) (L : DerivedCategory (ModuleCat.{max u v, u} S)) (i : ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{max u v, u} R) i).obj
        ((derivedRestrictionOfScalars σ).obj L) ≅
      (ModuleCat.restrictScalars σ).obj
        ((DerivedCategory.homologyFunctor (ModuleCat.{max u v, u} S) i).obj L) :=
  let K := DerivedCategory.Q.objPreimage L
  let FK := ((ModuleCat.restrictScalars σ).mapHomologicalComplex (up ℤ)).obj K
  let eS :
      (DerivedCategory.homologyFunctor (ModuleCat.{max u v, u} S) i).obj L ≅ K.homology i :=
    ((DerivedCategory.homologyFunctor (ModuleCat.{max u v, u} S) i).mapIso
      (DerivedCategory.Q.objObjPreimageIso L)).symm ≪≫
      (DerivedCategory.homologyFunctorFactors (ModuleCat.{max u v, u} S) i).app K
  (DerivedCategory.homologyFunctor (ModuleCat.{max u v, u} R) i).mapIso
      ((((derivedRestrictionOfScalars σ).mapIso
        (DerivedCategory.Q.objObjPreimageIso L)).symm) ≪≫
        ((ModuleCat.restrictScalars σ).mapDerivedCategoryFactors.app K)) ≪≫
    (DerivedCategory.homologyFunctorFactors (ModuleCat.{max u v, u} R) i).app FK ≪≫
    (K.sc i).mapHomologyIso (ModuleCat.restrictScalars σ) ≪≫
      (ModuleCat.restrictScalars σ).mapIso eS.symm

end CategoryTheory.ModuleCat
