/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.DifferentialGraded.Functor.HomComplex
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.ChangeOfRings
public import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
public import Mathlib.CategoryTheory.Shift.Linear
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Biproduct
public import ReasLib.CategoryTheory.MorphismProperty.SaturatedMultiplicativeSystem
public import ReasLib.CategoryTheory.ObjectProperty.Localization.Triangulated.VerdierQuotient

/-!
# Cross-Hom Differential Graded Bimodules

The enriched Hom complex from `K` to `L` carries commuting actions by the endomorphism
DG algebras of `L` and `K`, through postcomposition and precomposition respectively.
-/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory
open DifferentialGradedCategory
open scoped DifferentialGradedCategory DifferentialGradedModule

namespace DifferentialGradedCategory.HomComplex

variable {R : Type u} [CommRing R]
variable {C : Type v} [D : DifferentialGradedCategory.{u, v, w} R C]

/-- Graded precomposition of an element of `homComplex K L` by an endomorphism of `K`. -/
def rightMulValue (K L : C) (p i : ℤ) (f : K ⟶[p] L) (a : K ⟶[i] K) :
    K ⟶[p + i] L :=
  castHom (add_comm i p) (D.comp f a)

/-- Graded postcomposition of an element of `homComplex K L` by an endomorphism of `L`. -/
def leftMulValue (K L : C) (i p : ℤ) (a : L ⟶[i] L) (f : K ⟶[p] L) :
    K ⟶[i + p] L :=
  castHom (add_comm p i) (D.comp a f)

end DifferentialGradedCategory.HomComplex
