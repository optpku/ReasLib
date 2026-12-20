/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Abelian.FunctorialInjectives.Definition
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import ReasLib.CategoryTheory.Functor.Exactness.Additive

/-!
# Functorial injective embeddings through adjunctions

This leaf transfers a functorial choice of injective embeddings along an adjunction.
-/

@[expose] public section

open CategoryTheory.Limits

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

noncomputable section

variable {A : Type u₁} [Category.{v₁} A]
variable {B : Type u₂} [Category.{v₂} B]
variable {u : A ⥤ B} {v : B ⥤ A}
variable [HasFunctorialInjectives A]

/-- The endofunctor of injective targets transferred through the adjunction. -/
noncomputable abbrev adjointInjectiveFunctor (_adj : v ⊣ u) : B ⥤ B :=
  v ⋙ HasFunctorialInjectives.functor ⋙ u

/-- The injective target in `B` obtained by applying the right adjoint to the chosen
injective target of `v.obj X`. -/
noncomputable abbrev adjointInjectiveObj (_adj : v ⊣ u) (X : B) : B :=
  u.obj (HasFunctorialInjectives.obj (v.obj X))

/-- The transferred injective embedding of `X`. -/
noncomputable abbrev adjointInjectiveApp (adj : v ⊣ u) (X : B) :
    X ⟶ adjointInjectiveObj adj X :=
  adj.homEquiv X _ (HasFunctorialInjectives.ι.app (v.obj X))

/-- The map between transferred injective targets induced by a morphism. -/
noncomputable abbrev adjointInjectiveMap (_adj : v ⊣ u) {X Y : B} (f : X ⟶ Y) :
    adjointInjectiveObj _adj X ⟶ adjointInjectiveObj _adj Y :=
  u.map (HasFunctorialInjectives.map (v.map f))

namespace HasFunctorialInjectives

end HasFunctorialInjectives

end

end CategoryTheory
