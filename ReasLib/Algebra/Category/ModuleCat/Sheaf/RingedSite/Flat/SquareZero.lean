/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.CategoryTheory.Monoidal.SquareZero
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Tactic.CrossRefAttribute

/-!
# Flatness and square-zero reductions of module sheaves

A square-zero reduction consists of two short exact sequences: the square-zero kernel sequence of
structure sheaves and the quotient presentation of the module.  Packaging the exactness at the
`ShortComplex.ShortExact` level removes the asymmetric collection of separate mono, exact, and epi
fields and gives downstream code the standard homological API immediately.
-/

@[expose] public section

open CategoryTheory
open scoped MonoidalCategory

noncomputable section

universe u v

namespace SheafOfModules.RingedSite

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {O' O : Sheaf J CommRingCat.{max u v}}

namespace SquareZeroReduction

/-- The kernel sequence `I ⟶ O' ⟶ O` associated to a same-site reduction. -/
noncomputable def idealSequence (alpha : O' ⟶ O)
    (I : ringedSiteModuleCategory J O')
    (i : I ⟶ unitModule J O')
    (h : i ≫ SheafOfModules.unitToPushforwardObjUnit
      (ringedSiteStructureMap alpha) = 0) :
    ShortComplex (ringedSiteModuleCategory J O') :=
  ShortComplex.mk i
    (SheafOfModules.unitToPushforwardObjUnit (ringedSiteStructureMap alpha)) h

end SquareZeroReduction

namespace IsSquareZeroReduction

variable {alpha : O' ⟶ O}
variable {I : ringedSiteModuleCategory J O'} {i : I ⟶ unitModule J O'}
variable {F' : ringedSiteModuleCategory J O'} {F : ringedSiteModuleCategory J O}

variable {quot : F' ⟶ (restrictionAlong alpha).obj F}

end IsSquareZeroReduction

end SheafOfModules.RingedSite
