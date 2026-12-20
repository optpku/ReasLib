/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Abelian.RightDerived
public import ReasLib.Algebra.Homology.HomologicalComplex.PreservesHomology
public import ReasLib.CategoryTheory.Functor.Exactness.Additive
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Composition formulas for ordinary right derived functors

Right derived functors commute with postcomposition by a homology-preserving functor. They also
commute with precomposition by a homology-preserving functor that preserves injective objects.
The comparison isomorphisms are built from explicit injective resolutions; only their naturality
is deferred.
-/

@[expose] public section

open CategoryTheory.Limits

noncomputable section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.NatIso

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
variable {B : Type u₂} [Category.{v₂} B] [Abelian B]
variable [HasInjectiveResolutions A]

end CategoryTheory.NatIso

namespace CategoryTheory.Functor.RightDerived

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
variable {B : Type u₂} [Category.{v₂} B] [Abelian B]
variable {C : Type u₃} [Category.{v₃} C] [Abelian C]

/-- The objectwise comparison between deriving a composite and applying a
homology-preserving functor after deriving. -/
noncomputable def postcompObjIso
    (F : A ⥤ B) (G : B ⥤ C) [F.Additive] [G.Additive] [G.PreservesHomology]
    [HasInjectiveResolutions A] (q : ℕ) (X : A) :
    ((F ⋙ G).rightDerived q).obj X ≅ (F.rightDerived q ⋙ G).obj X :=
  let I := injectiveResolution X
  I.isoRightDerivedObj (F ⋙ G) q ≪≫
    (HomologicalComplex.homologyFunctor C (ComplexShape.up ℕ) q).mapIso
      ((mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (ComplexShape.up ℕ)).symm.app
        I.cocomplex) ≪≫
    ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).mapHomologyIso G q ≪≫
    G.mapIso (I.isoRightDerivedObj F q).symm

end CategoryTheory.Functor.RightDerived
