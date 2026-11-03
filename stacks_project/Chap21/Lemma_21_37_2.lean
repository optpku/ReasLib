/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.LowerShriek
import StacksCheckRecall

@[expose] public section

-- Local instance justification (defeq pin): the explicit single-complex checks use the standard
-- derived-category quotient underlying the ringed-site ModuleDerived presentation.
attribute [local instance] HasDerivedCategory.standard

open CategoryTheory RingedSite.Cocontinuous
open SheafOfModules.Localization

noncomputable section

universe z uC vC uD vD w

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable (f : C ⥤ D) [f.IsContinuous J K] [f.IsCocontinuous J K]
variable (R : Sheaf K RingCat.{w})

/-!
# Lemma 21.37.2

The Stacks existence statements remain unconditional. The functor, adjunction, and generator
isomorphism consume the corresponding supplied certificates while their proofs remain pending.
-/

section Existence

variable [UnivLE.{max uC vC, z}] [UnivLE.{max uD vD, z}]

/- Lemma 21.37.2 (07AC) (1): existence of the total left-derived lower shriek. -/

/- Lemma 21.37.2 (07AC) (2): the absolute-derived adjunction certificate exists. -/

/- Lemma 21.37.2 (07AC) (2): the derived adjunction for the supplied certificate. -/

end Existence

section Generator

variable (U : C)
variable [HasLowerShriek.{w} (inverseImageRingSheaf (J := J) (K := K) f R)]
variable [HasLowerShriek.{w} R]
variable [UnivLE.{max uC vC, w}] [UnivLE.{max uD vD, w}]

/- Lemma 21.37.2 (07AC) (3): the localized structure module computes the derived value. -/

/- Lemma 21.37.2 (07AC) (3): the derived generator calculation for the supplied computation. -/

end Generator
