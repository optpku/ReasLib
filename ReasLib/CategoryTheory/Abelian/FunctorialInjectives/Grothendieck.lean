/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Abelian.FunctorialInjectives.Definition

@[expose] public section

namespace CategoryTheory

universe w v u

namespace IsGrothendieckAbelian

open MorphismProperty
open ZeroObject

variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]

/-- The canonical injective-presentation arrow in a Grothendieck abelian category, obtained by
functorially factoring the zero map. -/
@[stacks 079H "injective-presentation arrow"]
noncomputable def injectiveArrow (X : C) : Arrow C :=
  Arrow.mk (IsGrothendieckAbelian.monoMapFactorizationDataRlp (0 : X ⟶ (0 : C))).i

/-- The functorial factorization datum underlying the chosen Grothendieck injective embeddings. -/
noncomputable abbrev injectiveFactorization :=
  functorialFactorizationData (monomorphisms C) (monomorphisms C).rlp

end IsGrothendieckAbelian

end CategoryTheory
