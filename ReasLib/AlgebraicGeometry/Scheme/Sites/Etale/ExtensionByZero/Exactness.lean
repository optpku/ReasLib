/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ExtensionByZero
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Exactness of étale extension by zero

For an étale morphism `j : U ⟶ X`, exactness of extension by zero concerns
preservation of short exact sequences of sheaves of modules. This module
sets up the abelian categories on the two small étale sites, the left Kan
extension of presheaves along the opposite of étale restriction, and weak
sheafification on the target site.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Scheme

variable {U X : Scheme.{u}} {Λ : Type v} [CommRing Λ]
variable (j : U ⟶ X) [Etale j]
variable [Abelian (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [Abelian (Sheaf U.smallEtaleTopology (ModuleCat.{v} Λ))]

variable [∀ F : U.Etaleᵒᵖ ⥤ ModuleCat.{v} Λ,
  (etaleRestriction j).op.HasLeftKanExtension F]
variable [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{v} Λ)]

end AlgebraicGeometry.Scheme
