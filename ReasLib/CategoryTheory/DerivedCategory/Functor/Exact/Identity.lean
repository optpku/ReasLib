/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact
public import ReasLib.CategoryTheory.Functor.Exactness.Identity
import Mathlib.Tactic.CrossRefAttribute

/-!
# Identity exact functors on derived categories

The derived functor of the bundled exact identity is canonically naturally
isomorphic to the identity of the derived category.  The comparison is
constructed from localization liftings and does not choose representatives.
-/

@[expose] public section

open CategoryTheory
open ComplexShape

noncomputable section

universe w v u

namespace CategoryTheory.ExactFunctor.MapDerivedCategory

variable (A : Type u) [Category.{v} A] [Abelian A]
  [HasDerivedCategory.{w} A]

/-- The identity map on cochain complexes followed by localization is
canonically the localization functor. -/
@[stacks 015F "factorization for the exact derived identity"]
noncomputable def idFactors :
    (ExactFunctor.id A).obj.mapHomologicalComplex (up ℤ) ⋙
        (DerivedCategory.Q : CochainComplex A ℤ ⥤ DerivedCategory A) ≅
      (DerivedCategory.Q : CochainComplex A ℤ ⥤ DerivedCategory A) :=
  Functor.isoWhiskerRight
      (Functor.mapHomologicalComplexIdIso A (up ℤ))
      (DerivedCategory.Q : CochainComplex A ℤ ⥤ DerivedCategory A) ≪≫
    Functor.leftUnitor
      (DerivedCategory.Q : CochainComplex A ℤ ⥤ DerivedCategory A)

/-- Passage to the derived category sends the bundled exact identity to the
identity functor, up to its canonical localization comparison. -/
@[stacks 015F "passage to derived categories preserves the exact identity"]
noncomputable def idFunctorIso :
    (ExactFunctor.id A).mapDerivedCategory ≅
      Functor.id (DerivedCategory A) :=
  Localization.liftNatIso
    (DerivedCategory.Q : CochainComplex A ℤ ⥤ DerivedCategory A)
    (HomologicalComplex.quasiIso A (up ℤ))
    ((ExactFunctor.id A).obj.mapHomologicalComplex (up ℤ) ⋙
      (DerivedCategory.Q : CochainComplex A ℤ ⥤ DerivedCategory A))
    (DerivedCategory.Q : CochainComplex A ℤ ⥤ DerivedCategory A)
    (ExactFunctor.id A).mapDerivedCategory
    (Functor.id (DerivedCategory A))
    (idFactors A)

/-- The objectwise identity comparison for the derived functor of the
bundled exact identity. -/
noncomputable abbrev idObjIso (K : DerivedCategory A) :
    (ExactFunctor.id A).mapDerivedCategory.obj K ≅ K :=
  (idFunctorIso A).app K

namespace idFunctorIso

end idFunctorIso

end CategoryTheory.ExactFunctor.MapDerivedCategory
