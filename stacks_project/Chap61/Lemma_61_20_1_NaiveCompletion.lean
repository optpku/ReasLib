/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.RingTheory.Noetherian.Defs
public import ReasLib.RingTheory.Ideal.FiniteGeneration.Family
public import stacks_project.Chap52.Lemma_52_6_16_ExtendedCech
public import stacks_project.Chap52.Remark_52_6_13_Comparison_with_completion
public import stacks_project.Chap52.Remark_52_6_15_Completed_tensor_product
import Mathlib.Tactic.CrossRefAttribute

/-!
# Constant Noetherian ring and ideal sheaves

The constant sheaf `underline(Λ)` and the constant ideal sheaf of `I ⊂ Λ` used by
derived completion in the constant Noetherian case.
-/

@[expose] public section

open CategoryTheory Opposite
open SheafOfModules.RingedSite
open SheafOfModules.RingedSite.ExtendedCech
open SheafOfModules.RingedSite.IdealSheaf

noncomputable section

universe u

namespace RingedSite.Hom.ModuleDerived

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)
variable [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
variable [J.HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]
variable [HasWeakSheafify J AddCommGrpCat.{u}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [HasWeakSheafify J CommRingCat.{u}]
variable [J.WEqualsLocallyBijective CommRingCat.{u}]
variable {Λ : Type u} [CommRing Λ]

/-- The constant sheaf of commutative rings `underline(Λ)` on a site. -/
abbrev constantRingSheaf (Λ : Type u) [CommRing Λ] : Sheaf J CommRingCat.{u} :=
  (constantSheaf J CommRingCat.{u}).obj (CommRingCat.of Λ)

/-- The sheafification unit of the constant ring presheaf with value `Λ`. -/
abbrev constantRingUnit (Λ : Type u) [CommRing Λ] :
    (Functor.const Cᵒᵖ).obj (CommRingCat.of Λ) ⟶ (constantRingSheaf J Λ).obj :=
  toSheafify J ((Functor.const Cᵒᵖ).obj (CommRingCat.of Λ))

/-- The image of a ring element under the sheafification unit of the constant ring
presheaf. -/
def constantSectionValue (a : Λ) (U : Cᵒᵖ) :
    (constantRingSheaf J Λ).obj.obj U :=
  ((constantRingUnit J Λ).app U).hom a

variable [IsNoetherianRing Λ]

end RingedSite.Hom.ModuleDerived
