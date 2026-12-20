/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import ReasLib.CategoryTheory.Action.ModuleCat.OpenStabilizer.Definition
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Adjunction

/-!
# Change-of-scalars maps for actions on modules

For a ring homomorphism `R →+* S`, this module uses the extension–restriction
adjunction to transpose the underlying module maps of equivariant morphisms
in both directions. These maps support change of scalars for actions with
open stabilizers.

For the canonical map `ℤ →+* R`, the same adjunction sends the integer-cast
map into the restricted regular `R)-module to the canonical map `R ⊗[ℤ] ℤ ⟶ R`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits
universe u

namespace CategoryTheory.Action.ModuleCat.DiscreteModuleCat

variable {R S G : Type u} [CommRing R] [CommRing S]
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The module morphism underlying the forward action-level adjunction equivalence. -/
def actionHomEquivToModule (f : R →+* S)
    {X : Action (ModuleCat R) G} {Y : Action (ModuleCat S) G}
    (g : ((ModuleCat.extendScalars f).mapAction G).obj X ⟶ Y) :
    X.V ⟶ (ModuleCat.restrictScalars f).obj Y.V :=
  (ModuleCat.extendRestrictScalarsAdj f).homEquiv X.V Y.V g.hom

/-- The module morphism underlying the inverse action-level adjunction equivalence. -/
def actionHomEquivInvModule (f : R →+* S)
    {X : Action (ModuleCat R) G} {Y : Action (ModuleCat S) G}
    (g : X ⟶ ((ModuleCat.restrictScalars f).mapAction G).obj Y) :
    (ModuleCat.extendScalars f).obj X.V ⟶ Y.V :=
  ((ModuleCat.extendRestrictScalarsAdj f).homEquiv X.V Y.V).symm g.hom

/-- The integral scalar map into the restricted regular `R`-module. -/
def intCastModuleHom (R : Type) [CommRing R] :
    ModuleCat.of ℤ ℤ ⟶
      (ModuleCat.restrictScalars (Int.castRingHom R)).obj (ModuleCat.of R R) :=
  ModuleCat.semilinearMapAddEquiv (Int.castRingHom R)
    (ModuleCat.of ℤ ℤ) (ModuleCat.of R R) (Int.castRingHom R).toSemilinearMap

/-- The canonical module map `R ⊗[ℤ] ℤ ⟶ R`. -/
def extendTrivialModuleHom (R : Type) [CommRing R] :
    (ModuleCat.extendScalars (Int.castRingHom R)).obj (ModuleCat.of ℤ ℤ) ⟶
      ModuleCat.of R R :=
  ((ModuleCat.extendRestrictScalarsAdj (Int.castRingHom R)).homEquiv
    (ModuleCat.of ℤ ℤ) (ModuleCat.of R R)).symm (intCastModuleHom R)

end CategoryTheory.Action.ModuleCat.DiscreteModuleCat
