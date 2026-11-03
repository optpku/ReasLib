/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Constructible.Closure
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open AlgebraicGeometry

universe u v w

namespace CategoryTheory.Sheaf

variable (X : Scheme.{u})

section SetValued

variable (K : Type v) [SmallCategory K] [FinCategory K]

/- Lemma 59.71.6 (1): constructible sheaves of sets on `Xₑₜ` are closed under finite limits
inside `Sh(Xₑₜ)`. -/

/- Lemma 59.71.6 (2): constructible sheaves of sets on `Xₑₜ` are closed under finite colimits
inside `Sh(Xₑₜ)`. -/

end SetValued

section AbelianGroups

variable [Abelian (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})]

/- Lemma 59.71.6 (3): constructible abelian sheaves on `Xₑₜ` form a weak Serre subcategory
of `Ab(Xₑₜ)`. -/

end AbelianGroups

section Modules

variable {Λ : Type w} [Ring Λ] [IsNoetherianRing Λ]
variable [∀ Y : Scheme.{u}, HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{w} Λ)]
variable [∀ (Y : Scheme.{u}) (U : Y.Etale),
  HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{w} Λ)]
variable [Abelian (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ))]
variable [∀ (Y : Scheme.{u}) (f : Y ⟶ X) (P : X.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ),
  (Scheme.smallEtalePullback f).op.HasLeftKanExtension P]

/- Lemma 59.71.6 (4): for a Noetherian ring `Λ`, constructible sheaves of `Λ`-modules on
`Xₑₜ` form a weak Serre subcategory of `Mod(Xₑₜ, Λ)`. -/

end Modules

end CategoryTheory.Sheaf
