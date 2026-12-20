/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.CategoryTheory.ObjectProperty.CompleteLattice
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import ReasLib.Algebra.Category.CommAlgCat.Over.SquareZero
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic

/-!
# Finitely generated square-zero extensions in `S`-Alg/`R`

The restriction of `M ↦ R[M]` to finitely generated `R`-modules, the object
`R` of `S`-Alg/`R`, and the condition that a strictly full subcategory contains
every `R[M]`.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits ZeroObject

universe u

namespace TrivSqZeroExt

variable (S R : Type u) [CommRing S] [CommRing R] [Algebra S R]

/-- The object `R` of `S`-Alg/`R`, as the identity arrow on `CommAlgCat.of S R`. -/
def overSelf : Over (CommAlgCat.of S R) :=
  Over.mk (𝟙 (CommAlgCat.of S R))

/-- `overSelf` is the identity arrow of `R` in `S`-Alg/`R`. -/
theorem overSelf_eq : overSelf S R = Over.mk (𝟙 (CommAlgCat.of S R)) := rfl

/-- The functor `Mod^{fg}_R ⥤ S`-Alg/`R` sending a finitely generated module `M` to
the trivial square-zero extension `R[M]`. -/
def fgOverFunctor : FGModuleCat.{u} R ⥤ Over (CommAlgCat.of S R) :=
  forget₂ (FGModuleCat.{u} R) (ModuleCat.{u} R) ⋙ overFunctor S R

/-- Objects of `fgOverFunctor` are the square-zero extensions of the underlying
modules. -/
theorem fgOverFunctor_obj (M : FGModuleCat.{u} R) :
    (fgOverFunctor S R).obj M =
      (overFunctor S R).obj ((forget₂ (FGModuleCat.{u} R) (ModuleCat.{u} R)).obj M) :=
  rfl

/-- Morphisms of `fgOverFunctor` are the induced square-zero algebra maps. -/
theorem fgOverFunctor_map {M N : FGModuleCat.{u} R} (f : M ⟶ N) :
    (fgOverFunctor S R).map f =
      (overFunctor S R).map ((forget₂ (FGModuleCat.{u} R) (ModuleCat.{u} R)).map f) :=
  rfl

/-- `fgOverFunctor` is the composite of `forget₂` with `overFunctor`. -/
theorem fgOverFunctor_comp_eq :
    fgOverFunctor S R = forget₂ (FGModuleCat.{u} R) (ModuleCat.{u} R) ⋙ overFunctor S R :=
  rfl

end TrivSqZeroExt

namespace CategoryTheory.ObjectProperty

open TrivSqZeroExt

variable {S R : Type u} [CommRing S] [CommRing R] [Algebra S R]

/-- A property of objects of `S`-Alg/`R` contains every trivial square-zero extension
`R[M]` of a finitely generated `R`-module. -/
@[mk_iff]
class ContainsFGTrivSqZeroExt (P : ObjectProperty (Over (CommAlgCat.of S R))) : Prop where
  /-- Every `R[M]` for `M` finitely generated satisfies `P`. -/
  obj_fgOverFunctor : ∀ M : FGModuleCat.{u} R, P ((fgOverFunctor S R).obj M)

/-- The whole over-category `S`-Alg/`R` contains every `R[M]`. -/
instance instContainsFGTrivSqZeroExt_top :
    (⊤ : ObjectProperty (Over (CommAlgCat.of S R))).ContainsFGTrivSqZeroExt where
  obj_fgOverFunctor _ := trivial

/-- An object `R[M]` of `S`-Alg/`R` satisfies a property that contains all finitely
generated square-zero extensions. -/
instance instIs_fgOverFunctor {P : ObjectProperty (Over (CommAlgCat.of S R))}
    [P.ContainsFGTrivSqZeroExt] {M : FGModuleCat.{u} R} :
    P.Is ((fgOverFunctor S R).obj M) :=
  ⟨ContainsFGTrivSqZeroExt.obj_fgOverFunctor M⟩

end CategoryTheory.ObjectProperty

namespace TrivSqZeroExt

open CategoryTheory.ObjectProperty

variable {S R : Type u} [CommRing S] [CommRing R] [Algebra S R]
variable {P : ObjectProperty (Over (CommAlgCat.of S R))}

/-- The restriction `Mod^{fg}_R ⥤ C` of `M ↦ R[M]` through a subcategory containing
every `R[M]`. -/
def fgLift (P : ObjectProperty (Over (CommAlgCat.of S R))) [P.ContainsFGTrivSqZeroExt] :
    FGModuleCat.{u} R ⥤ P.FullSubcategory :=
  P.lift (fgOverFunctor S R) ContainsFGTrivSqZeroExt.obj_fgOverFunctor

/-- Objects of `fgLift` are the square-zero extensions `R[M]` as objects of `C`. -/
theorem fgLift_obj (P : ObjectProperty (Over (CommAlgCat.of S R))) [P.ContainsFGTrivSqZeroExt]
    (M : FGModuleCat.{u} R) :
    ((fgLift P).obj M).obj = (fgOverFunctor S R).obj M := rfl

/-- Composing `fgLift` with the inclusion of `C` recovers `fgOverFunctor`. -/
theorem fgLift_comp_ι (P : ObjectProperty (Over (CommAlgCat.of S R))) [P.ContainsFGTrivSqZeroExt] :
    fgLift P ⋙ P.ι = fgOverFunctor S R := rfl

end TrivSqZeroExt
