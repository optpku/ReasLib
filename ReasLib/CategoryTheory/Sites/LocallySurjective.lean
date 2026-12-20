/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Locally surjective morphisms of sheaves

This leaf provides functorial and pullback API for local surjectivity of
`Type`-valued sheaves.  It is deliberately separate from any particular
morphism-of-topoi presentation.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe uC uD uE uA vC vD vE vA wJ wK wM wA

namespace CategoryTheory

namespace Functor

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- A functor between categories of type-valued sheaves preserves locally
surjective morphisms.  The source witness is an explicit argument so the API
can be used without introducing a local instance. -/
class PreservesLocallySurjective
    (F : Sheaf J (Type wJ) ⥤ Sheaf K (Type wK)) : Prop where
  /-- Locally surjective maps remain locally surjective after applying `F`. -/
  map {X Y : Sheaf J (Type wJ)} (f : X ⟶ Y) :
    Sheaf.IsLocallySurjective f → Sheaf.IsLocallySurjective (F.map f)

end Functor

namespace Adjunction

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable {L : Sheaf J (Type wJ) ⥤ Sheaf K (Type wK)}
variable {R : Sheaf K (Type wK) ⥤ Sheaf J (Type wJ)}

end Adjunction

namespace Sheaf

variable {C : Type uC} [Category.{vC} C]
variable {J : GrothendieckTopology C}

section KernelPair

variable {F G : Sheaf J (Type wJ)} {φ : F ⟶ G}

/-- The kernel-pair cofork of an explicitly locally surjective morphism of
type-valued sheaves is a coequalizer in a regular-epi sheaf category. -/
noncomputable def IsLocallySurjective.isColimitCofork
    [IsRegularEpiCategory (Sheaf J (Type wJ))]
    (hφ : IsLocallySurjective φ) :
    IsColimit (Cofork.ofπ φ pullback.condition) :=
  @isColimitCoforkOfEffectiveEpi _ _ _ _ φ
    ((@regularEpiOfEpi _ _ _ _ _ φ
      (@epi_of_isLocallySurjective' _ _ _ _ _ φ hφ)).effectiveEpi)
    (pullback.cone φ φ) (pullback.isLimit φ φ)

end KernelPair

section CoefficientForget

variable {A : Type uA} [Category.{vA} A]
variable {FA : A → A → Type*} {CA : A → Type wA}
variable [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{wA} A FA]

end CoefficientForget

end Sheaf

end CategoryTheory
