/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Injective.Baer.Step

@[expose] public section

/-!
# Functoriality of the One-Step Baer Construction

Reindexing the two categorical coproducts along a module morphism gives a map of the defining
spans and hence a map of pushouts.  This file packages those maps into the Baer step functor and
records its natural monomorphism and ideal-extension API.
-/

open CategoryTheory Limits

universe v u

namespace ModuleCat.Baer

variable (R : Type u) [Ring R]

namespace Index

/-- Postcomposition by `f` sends a Baer index over `M` to one over `N`. -/
abbrev map {M N : ModuleCat.{max u v} R} (f : M ⟶ N) : Index R M → Index R N :=
  fun j ↦ ⟨j.1, j.2 ≫ f⟩

end Index

/-- The reindexing map between the coproducts of ideal domains. -/
noncomputable def idealCoproductMap {M N : ModuleCat.{max u v} R} (f : M ⟶ N) :
    idealCoproduct R M ⟶ idealCoproduct R N :=
  Sigma.map' (Index.map R f) fun _ ↦ 𝟙 _

/-- The reindexing map between the coproducts of copies of `R`. -/
noncomputable def ringCoproductMap {M N : ModuleCat.{max u v} R} (f : M ⟶ N) :
    ringCoproduct R M ⟶ ringCoproduct R N :=
  Sigma.map' (Index.map R f) fun _ ↦ 𝟙 _

/-- The extension from `R` associated to an indexed map from an ideal into `M`. -/
@[stacks 05NW "ideal-map extension"]
noncomputable def liftedIdealLift (M : ModuleCat.{max u v} R) (I : Ideal R)
    (φ : idealObject R I ⟶ M) : ringObject R ⟶ step R M :=
  ringι R M ⟨I, φ⟩ ≫ fromRing R M

/-- The lifted ideal object is canonically isomorphic to the original ideal module when no
universe enlargement is needed. -/
def idealObjectIso (I : Ideal R) :
    idealObject.{0, u} R I ≅ ModuleCat.of R I :=
  ULift.moduleEquiv.toModuleIso

/-- The lifted regular module is canonically isomorphic to the original regular module when no
universe enlargement is needed. -/
def ringObjectIso : ringObject.{0, u} R ≅ ModuleCat.of R R :=
  ULift.moduleEquiv.toModuleIso

/-- The extension from `R` associated to an ordinary map from an ideal into a same-universe
module. -/
@[stacks 05NW "ordinary ideal lift"]
noncomputable def idealLift (M : ModuleCat.{u} R) (I : Ideal R)
    (φ : ModuleCat.of R I ⟶ M) : ModuleCat.of R R ⟶ step.{0, u} R M :=
  (ringObjectIso R).inv ≫
    liftedIdealLift.{0, u} R M I ((idealObjectIso R I).hom ≫ φ)

end ModuleCat.Baer
