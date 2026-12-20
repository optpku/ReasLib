/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus

/-!
# Homology of the total right derived functor on injective complexes
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Functor
open DerivedCategory.Plus (Qh homologyFunctor)

noncomputable section

universe wA wB vA vB uA uB

namespace CategoryTheory.Functor.RightDerived
namespace Bounded

variable {A : Type uA} [Category.{vA} A] [Abelian A]
variable {B : Type uB} [Category.{vB} B] [Abelian B]
variable [HasDerivedCategory.{wA} A] [HasDerivedCategory.{wB} B]
variable (F : A ⥤ B) [F.Additive] [EnoughInjectives A]

/-- Homology of the image of a termwise-injective bounded-below complex is canonically
isomorphic to homology after applying the total right derived functor. -/
noncomputable def injectiveHomologyIso
    (K : CochainComplex.Plus A) [∀ n : ℤ, Injective (K.obj.X n)] (i : ℤ) :
    ((CochainComplex.Plus.ι B).obj (F.mapCochainComplexPlus.obj K)).homology i ≅
      (homologyFunctor B i).obj
        (F.rightDerivedFunctorPlus.obj (Qh.obj ((HomotopyCategory.Plus.quotient A).obj K))) := by
  let L' : CochainComplex (InjectiveObject A) ℤ :=
    HomologicalComplex.liftObjectProperty (isInjective A) K.obj (fun n => inferInstance)
  let L : CochainComplex.Plus (InjectiveObject A) := ⟨L', by
    obtain ⟨n, hn⟩ := (CochainComplex.plus_iff A K.obj).mp K.property
    refine ⟨n, (CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff
      L' (InjectiveObject.ι A) n).mp ?_⟩
    exact hn⟩
  letI : IsIso (F.rightDerivedFunctorPlusUnith.app
      ((HomotopyCategory.Plus.quotient A).obj K)) := by
    change IsIso (F.rightDerivedFunctorPlusUnith.app
      ((HomotopyCategory.Plus.quotient A).obj
        ((InjectiveObject.ι A).mapCochainComplexPlus.obj L)))
    infer_instance
  exact
    (HomotopyCategory.homologyFunctorFactors B (ComplexShape.up ℤ) i).symm.app
        (F.mapCochainComplexPlus.obj K).obj ≪≫
      (HomotopyCategory.homologyFunctor B (ComplexShape.up ℤ) i).mapIso
        ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).symm.app K.obj) ≪≫
      (DerivedCategory.homologyFunctorFactorsh B i).symm.app
        (F.mapHomotopyCategoryPlus.obj ((HomotopyCategory.Plus.quotient A).obj K)).obj ≪≫
      (homologyFunctor B i).mapIso
        (asIso (F.rightDerivedFunctorPlusUnith.app
          ((HomotopyCategory.Plus.quotient A).obj K)) :
          (F.mapHomotopyCategoryPlus ⋙ Qh).obj
              ((HomotopyCategory.Plus.quotient A).obj K) ≅
            (Qh ⋙ F.rightDerivedFunctorPlus).obj
              ((HomotopyCategory.Plus.quotient A).obj K))

end Bounded
end RightDerived
end Functor
end CategoryTheory
