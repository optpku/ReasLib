/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Restriction
import ReasLib.CategoryTheory.Adjunction.SimplicialResolution.Evaluation
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.PrincipalParts.FirstOrder.BaseChange
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Simplicial
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CotangentComplex
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CotangentComplex.AtiyahExtension
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Simplicial.Assembly
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.SimplicialAugmentation

/-!
# Simplicial first principal-parts sequence along a standard resolution

For a homomorphism of ring sheaves `φ : A ⟶ B` and a `B`-module sheaf `F`, this module assembles
the degreewise first principal-parts extensions of `F` along the standard resolution `P_• ⟶ B`
into a short complex of simplicial `P_•`-modules.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite
open SheafOfModules.RingedSite
open SheafOfModules.RingedSite.CotangentComplex
open SheafOfModules.RingedSite.PrincipalParts
open CategoryTheory.SimplicialSite
open scoped Simplicial

noncomputable section

-- Coherence lemmas remain private implementation details of the exposed assembly.
set_option backward.privateInPublic true

universe u

namespace SheafOfModules.RingedSite.CotangentComplex

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
variable [J.HasSheafCompose (CategoryTheory.forget CommRingCat.{u})]
variable [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat.{u})]
variable [HasWeakSheafify J CommRingCat.{u}]
variable [HasWeakSheafify J AddCommGrpCat.{u}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [HasColimitsOfShape (Discrete WalkingPair) CommRingCat.{u}]
variable [GrothendieckTopology.HasSheafCompose (SimplicialSite.topology J)
    (forget₂ CommRingCat.{u} RingCat.{u})]
variable {A B : Sheaf J CommRingCat.{u}}

variable (φ : A ⟶ B) (F : ringedSiteModuleCategory J B)

end SheafOfModules.RingedSite.CotangentComplex
