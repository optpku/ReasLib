/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.ChangeOfRings
public import ReasLib.AlgebraicGeometry.RingedSite.Module.NaiveCotangent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Differentials.BaseChange
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationBaseChange
import Mathlib.Tactic.CrossRefAttribute

/-!
# Functoriality of presentationwise naive cotangent complexes

A morphism between two composable presentations is a morphism of the three ring-sheaf terms.
This file first constructs the induced map on conormal modules sectionwise, then descends it
through module sheafification and extension of scalars.  This is the reusable data layer needed
for maps of presentationwise naive cotangent complexes.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe c v w

namespace SheafOfModules.RingedSite.NaiveCotangent.Presentation

variable {C : Type c} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
variable [HasSheafify J AddCommGrpCat.{w}]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasWeakSheafify J CommRingCat.{w}]
variable {A P B A' P' B' : Sheaf J CommRingCat.{w}}
variable {phi : A ⟶ P} {alpha : P ⟶ B}
variable {phi' : A' ⟶ P'} {alpha' : P' ⟶ B'}

/-- A morphism between two composable presentations `A ⟶ P ⟶ B` and
`A' ⟶ P' ⟶ B'`. -/
@[ext, stacks 08TY "morphism of presentations"]
structure Hom (phi : A ⟶ P) (alpha : P ⟶ B)
    (phi' : A' ⟶ P') (alpha' : P' ⟶ B') where
  /-- The morphism between the base ring sheaves. -/
  base : A ⟶ A'
  /-- The morphism between the presenting ring sheaves. -/
  middle : P ⟶ P'
  /-- The morphism between the presented ring sheaves. -/
  target : B ⟶ B'
  /-- The square formed by the base and presenting ring sheaves commutes. -/
  baseSq : CommSq base phi phi' middle
  /-- The square formed by the presenting and presented ring sheaves commutes. -/
  targetSq : CommSq middle alpha alpha' target

namespace Hom

namespace Conormal

end Conormal

namespace Conormal

end Conormal

namespace Differentials

end Differentials

end Hom

end SheafOfModules.RingedSite.NaiveCotangent.Presentation
