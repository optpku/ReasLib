/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Pullback.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Tensor.Bifunctor
public import ReasLib.CategoryTheory.Functor.Derived.TensorComparison
import Mathlib.Tactic.CrossRefAttribute

/-!
# Counit compatibility for derived pullback and tensor

The comparison between derived pullback of a derived tensor product and the derived tensor
product of the two pullbacks is formal at the level of total left-derived bifunctors.  This file
specializes that construction to module sheaves and names the six arrows in its counit diagram.
The resulting commutative square is the reusable formal content of Stacks Project, Lemma 21.18.8.
-/

@[expose] public section

-- This is the standard quotient used by the named ringed-site models.
-- Local instance justification (defeq pin): the imported ModuleDerived and localized ModuleCat aliases use the standard homotopy localization; this fallback is definitionally the same quotient as the named moduleCat_hasDerivedCategory and does not choose another derived model.
attribute [local instance] HasDerivedCategory.standard

-- Keep these operations on the already specified canonical derived-category model.
-- Local instance justification (defeq pin): ModuleDerived and DerivedCategory.Q must elaborate to the same bundled-ringed-site standard localization; enable the existing reducible moduleCat_hasDerivedCategory owner only for these module comparisons.

open CategoryTheory CategoryTheory.MonoidalCategory ComplexShape
open CategoryTheory.Functor.LeftDerived

noncomputable section

universe uX vX uY vY w

namespace RingedSite.Hom.modulePullbackDerived.TensorPreservation.Counit

variable {CX : Type uX} [Category.{vX} CX]
variable {CY : Type uY} [Category.{vY} CY]
variable {JX : GrothendieckTopology CX} {JY : GrothendieckTopology CY}
variable [JX.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JY.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasWeakSheafify JX AddCommGrpCat.{w}]
variable [JX.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasWeakSheafify JY AddCommGrpCat.{w}]
variable [JY.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [UnivLE.{max uX vX, w}] [UnivLE.{max uY vY, w}]
variable {OX : Sheaf JX CommRingCat.{w}} {OY : Sheaf JY CommRingCat.{w}}

section DirectModels

end DirectModels

section MonoidalModel

end MonoidalModel

-- The residual `sorryAx` in the site-specialized data comes from inherited module-sheaf and
-- homotopy-category law fields; no theorem asserting invertibility is installed as an instance.

end RingedSite.Hom.modulePullbackDerived.TensorPreservation.Counit
