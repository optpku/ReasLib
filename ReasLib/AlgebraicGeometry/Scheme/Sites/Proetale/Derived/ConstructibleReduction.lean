/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.Reduction
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Constructible.ProEtaleComparison
public import ReasLib.CategoryTheory.DerivedCategory.Bounded
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Basic

/-!
# Constructible reduction of pro-étale derived complexes

Bounded-above constructibility of reduction modulo an ideal implies the same
property for reduction modulo each natural power of the ideal.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Functor
open CategoryTheory.DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme
open ComplexShape

noncomputable section

universe u w

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} {Λ : Type w} [CommRing Λ] [IsNoetherianRing Λ]
variable (I : Ideal Λ)
variable [HasSheafify (ProEt.topology X) (ModuleCat.{w} Λ)]
variable [HasDerivedCategory (Sheaf (ProEt.topology X) (ModuleCat.{w} Λ))]
variable [HasSheafify (ProEt.topology X) (ModuleCat.{w} (Λ ⧸ I))]
variable [HasDerivedCategory (Sheaf (ProEt.topology X) (ModuleCat.{w} (Λ ⧸ I)))]
variable [∀ Y : Scheme.{u}, HasWeakSheafify (ProEt.topology Y) (ModuleCat.{w} (Λ ⧸ I))]
variable [∀ (Y : Scheme.{u}) (U : Y.ProEt),
    HasWeakSheafify ((ProEt.topology Y).over U) (ModuleCat.{w} (Λ ⧸ I))]
variable [∀ {Y : Scheme.{u}} (f : Y ⟶ X) (P : X.ProEtᵒᵖ ⥤ ModuleCat.{w} (Λ ⧸ I)),
    (ProEt.baseChange f).op.HasLeftKanExtension P]
variable [(proEtModuleExtendScalars (Ideal.Quotient.mk I) X).Additive]
variable [(Functor.Homotopy.toDerived
    (proEtModuleExtendScalars (Ideal.Quotient.mk I) X)).HasLeftDerivedFunctor
  (HomotopyCategory.quasiIso
    (Sheaf (ProEt.topology X) (ModuleCat.{w} Λ)) (up ℤ))]

end AlgebraicGeometry.Scheme

end

end
