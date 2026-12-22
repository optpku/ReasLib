/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Differentials
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Pulling back morphisms induced by relative derivations

This file isolates the generic universal-property step behind pullback maps on relative
differentials.  A relative derivation with values in a pushforward module first descends from
the relative-differentials sheaf and is then transposed across the pullback-pushforward
adjunction.
-/

@[expose] public section

open CategoryTheory
open SheafOfModules.RingedSite

noncomputable section

universe u v

namespace SheafOfModules.RelativeDerivation

variable {C D : Type u} [Category.{v} C] [Category.{v} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {F : C ⥤ D} [F.IsContinuous J K]
variable {O₁ O₂ : Sheaf J CommRingCat.{max u v}}
variable {R : Sheaf K RingCat.{max u v}}
variable {alpha : Sheaf.ringSheafOfComm O₂ ⟶
  (F.sheafPushforwardContinuous RingCat.{max u v} J K).obj R}
variable [(SheafOfModules.pushforward alpha).IsRightAdjoint]
variable {M : SheafOfModules R} {phi : O₁ ⟶ O₂}

/-- A morphism out of the pullback of `relativeDifferentials phi` is induced by a relative
derivation with values in the corresponding pushforward module. -/
@[stacks 04BR "universal pullback descent"]
noncomputable def pullbackDesc
    (derivation : SheafOfModules.RelativeDerivation phi
      ((SheafOfModules.pushforward alpha).obj M)) :
    (SheafOfModules.pullback alpha).obj (relativeDifferentials phi) ⟶ M :=
  ((SheafOfModules.pullbackPushforwardAdjunction alpha).homEquiv _ _).symm
    (relativeDifferentialDesc phi derivation)

/-- The universal-property predicate characterizing `pullbackDesc derivation`. -/
def IsPullbackDesc
    (derivation : SheafOfModules.RelativeDerivation phi
      ((SheafOfModules.pushforward alpha).obj M))
    (tau : (SheafOfModules.pullback alpha).obj (relativeDifferentials phi) ⟶ M) : Prop :=
  (relativeDifferential phi).postcomp
      (((SheafOfModules.pullbackPushforwardAdjunction alpha).homEquiv _ _) tau).val =
    derivation

end SheafOfModules.RelativeDerivation
