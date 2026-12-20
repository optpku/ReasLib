/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.HomotopyCategory.Injective.Resolution
public import ReasLib.Algebra.Homology.CochainComplex.InjectiveResolution.Map
public import ReasLib.CategoryTheory.Localization.LocalizerMorphism.Resolution.Right.Functorial
public import ReasLib.CategoryTheory.Abelian.FunctorialInjectives.Adjunction
public import ReasLib.CategoryTheory.Abelian.FunctorialInjectives.Grothendieck
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Functorial Injective Resolutions of Bounded-Below Cochain Complexes

This leaf owns the strict, cochain-level form of a functorial injective resolution. Its primary
data are a functor into the category of quasi-isomorphisms to bounded-below termwise-injective
complexes and a strict section of the source projection. Passing to the homotopy category is
separate derived API, so downstream constructions can use either level without rebuilding the
resolution-arrow category.
-/

open CategoryTheory
open CategoryTheory.ObjectProperty

universe v u

namespace CochainComplex

variable (A : Type u) [Category.{v} A] [Abelian A]

/-- Stacks 0141: the category of bounded-below injective-resolution arrows `K ⟶ I`, where `I`
has injective terms and the arrow is a quasi-isomorphism. -/
@[stacks 0141]
abbrev InjRes :=
  ObjectProperty.FullSubcategory
    (fun X :
      Comma
        (𝟭 (Plus A))
        (ObjectProperty.ι
          (fun I : Plus A ↦ ∀ n : ℤ, Injective (I.obj.X n))) ↦
      QuasiIso X.hom.hom)

namespace InjRes

/-- The canonical inclusion of injective-resolution arrows into the ambient comma category. -/
abbrev ι :
    InjRes A ⥤
      Comma
        (𝟭 (Plus A))
        (ObjectProperty.ι
          (fun I : Plus A ↦ ∀ n : ℤ, Injective (I.obj.X n))) :=
  ObjectProperty.ι _

/-- The source complex of an injective-resolution arrow. -/
abbrev source : InjRes A ⥤ Plus A :=
  ι A ⋙ Comma.fst _ _

/-- The termwise-injective target of an injective-resolution arrow. -/
@[stacks 0141]
abbrev target : InjRes A ⥤ InjectivePlus A :=
  ι A ⋙ Comma.snd _ _

/-- The target of an injective-resolution arrow, viewed as a bounded-below cochain complex. -/
@[stacks 0141]
abbrev targetPlus : InjRes A ⥤ Plus A :=
  target A ⋙ ObjectProperty.ι _

/-- The source of an injective-resolution arrow, viewed as an ambient cochain complex. -/
@[stacks 0141]
abbrev sourceComplex : InjRes A ⥤ CochainComplex A ℤ :=
  source A ⋙ Plus.ι A

/-- The target of an injective-resolution arrow, viewed as an ambient cochain complex. -/
@[stacks 0141]
abbrev complex : InjRes A ⥤ CochainComplex A ℤ :=
  target A ⋙ InjectivePlus.ι A

/-- The canonical comparison from the source to the target of an injective-resolution arrow. -/
@[stacks 0141]
def comparison : source A ⟶ targetPlus A :=
  Functor.whiskerLeft (ι A)
    (Comma.natTrans (𝟭 (Plus A))
      (ObjectProperty.ι (fun I : Plus A ↦ ∀ n : ℤ, Injective (I.obj.X n))))

/-- The canonical comparison, viewed as a natural transformation of ambient cochain
complexes. -/
@[stacks 0141]
def comparisonComplex : sourceComplex A ⟶ complex A :=
  Functor.whiskerRight (comparison A) (Plus.ι A)

end InjRes

/-- Stacks 0141: a functorial bounded-below injective resolution is a strict section of the
source functor on the category of injective-resolution arrows. -/
@[stacks 0141]
structure FunctorialInjectiveResolution where
  /-- The chosen injective-resolution arrow for every bounded-below complex. -/
  toFunctor : Plus A ⥤ InjRes A
  /-- Forgetting the target and comparison arrow recovers the source complex strictly. -/
  toFunctor_comp_source : toFunctor ⋙ InjRes.source A = 𝟭 (Plus A)

namespace FunctorialInjectiveResolution

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The functorial termwise-injective target selected by `J`. -/
@[stacks 0141]
abbrev target (J : FunctorialInjectiveResolution A) : Plus A ⥤ InjectivePlus A :=
  J.toFunctor ⋙ InjRes.target A

/-- The functorial target selected by `J`, viewed as a bounded-below cochain complex. -/
@[stacks 0141]
abbrev targetPlus (J : FunctorialInjectiveResolution A) : Plus A ⥤ Plus A :=
  J.toFunctor ⋙ InjRes.targetPlus A

/-- The functorial target selected by `J`, viewed as an ambient cochain complex. -/
@[stacks 0141]
abbrev complex (J : FunctorialInjectiveResolution A) :
    Plus A ⥤ CochainComplex A ℤ :=
  J.target ⋙ InjectivePlus.ι A

/-- The natural quasi-isomorphism candidate from a bounded-below complex to its functorial
termwise-injective target. -/
@[stacks 0141]
def comparison (J : FunctorialInjectiveResolution A) :
    𝟭 (Plus A) ⟶ J.targetPlus :=
  eqToHom J.toFunctor_comp_source.symm ≫
    Functor.whiskerLeft J.toFunctor (InjRes.comparison A)

/-- The functorial comparison, viewed as a natural transformation of ambient cochain
complexes. -/
@[stacks 0141]
def comparisonComplex (J : FunctorialInjectiveResolution A) :
    Plus.ι A ⟶ J.complex :=
  Functor.whiskerRight J.comparison (Plus.ι A)

namespace HomotopyRealization

variable {J : FunctorialInjectiveResolution A}

end HomotopyRealization

end FunctorialInjectiveResolution

end CochainComplex
