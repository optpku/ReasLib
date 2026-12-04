/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.ExtensionByZero
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ExtensionByZero.Composition

/-!
# Composition setup for derived étale extension by zero

For two composable étale morphisms, this module gives the hypotheses for comparing
extension by zero along their composite with successive extensions by zero.
The setup requires the presheaf left Kan extensions for both maps and their
composite, as well as sheafification and derived categories of étale module
sheaves on all three schemes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme.Etale

variable {A B C : Scheme.{u}} (j : A ⟶ B) (k : B ⟶ C) [Etale j] [Etale k]
variable (Λ : Type v) [CommRing Λ]

variable [HasWeakSheafify A.smallEtaleTopology (ModuleCat.{v} Λ)]
variable [HasWeakSheafify B.smallEtaleTopology (ModuleCat.{v} Λ)]
variable [HasWeakSheafify C.smallEtaleTopology (ModuleCat.{v} Λ)]
variable [∀ F : A.Etaleᵒᵖ ⥤ ModuleCat.{v} Λ,
  (etaleRestriction j).op.HasLeftKanExtension F]
variable [∀ F : B.Etaleᵒᵖ ⥤ ModuleCat.{v} Λ,
  (etaleRestriction k).op.HasLeftKanExtension F]
variable [∀ F : A.Etaleᵒᵖ ⥤ ModuleCat.{v} Λ,
  (etaleRestriction (j ≫ k)).op.HasLeftKanExtension F]

variable [Abelian (Sheaf A.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [HasDerivedCategory (Sheaf A.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [Abelian (Sheaf B.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [HasDerivedCategory (Sheaf B.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [Abelian (Sheaf C.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [HasDerivedCategory (Sheaf C.smallEtaleTopology (ModuleCat.{v} Λ))]

end AlgebraicGeometry.Scheme.Etale

end
