/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.LocallyConstant.Morphism
import StacksCheckRecall

/-!
# Lemma 18.43.3

Compatibility facade for constant-chart covers of morphisms between locally constant sheaves.
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

section Types

variable [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
variable {F G : Sheaf J (Type w)} (φ : F ⟶ G)
variable [IsFiniteLocallyConstant F] [IsLocallyConstant G]

/- Lemma 18.43.3 (1): locally on a top cover, `φ` is induced by a map from a finite
constant type to a constant type. -/

end Types

section AddCommGroups

variable [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
variable {F G : Sheaf J AddCommGrpCat.{w}} (φ : F ⟶ G)
variable [IsFiniteLocallyConstantAddCommGrp F] [IsLocallyConstant G]

/- Lemma 18.43.3 (2): locally on a top cover, `φ` is induced by a homomorphism from a finite
constant abelian group to a constant abelian group. -/

end AddCommGroups

section Modules

variable {Λ : Type w} [Ring Λ]
variable [∀ U : C, HasWeakSheafify (J.over U) (ModuleCat.{w} Λ)]
variable {F G : Sheaf J (ModuleCat.{w} Λ)} (φ : F ⟶ G)
variable [IsFiniteTypeLocallyConstantModule F] [IsLocallyConstant G]

/- Lemma 18.43.3 (3): locally on a top cover, `φ` is induced by a linear map from a
finite-type constant `Λ`-module to a constant `Λ`-module. -/

end Modules

end CategoryTheory.Sheaf
