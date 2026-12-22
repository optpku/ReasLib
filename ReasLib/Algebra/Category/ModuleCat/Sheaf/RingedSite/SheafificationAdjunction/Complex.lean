/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction

/-!
# Fixed-ring module sheafification of cochain complexes

This file lifts the fixed-ring module-sheafification adjunction degreewise to cochain complexes.
It exposes the underlying presheaf complex and the induced linear equivalence on homogeneous
cochains, independently of any particular tensor-product construction.
-/

@[expose] public section

noncomputable section

universe u v w z

open CategoryTheory
open CochainComplex.HomComplex

namespace SheafOfModules.RingedSite.ModuleSheafification

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{z}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{z}]
variable (𝒪 : Sheaf J CommRingCat.{w})

/-- The underlying module-presheaf complex of a complex of module sheaves. -/
abbrev underlyingComplex
    (K : CochainComplex (ringedSiteModuleCategory.{u, v, z, w} J 𝒪) ℤ) :
    CochainComplex (PresheafOfModules.{z} (Sheaf.ringSheafOfComm 𝒪).obj) ℤ :=
  ((SheafOfModules.forget (Sheaf.ringSheafOfComm 𝒪)).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj K

end SheafOfModules.RingedSite.ModuleSheafification
