/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Localization.BaseChange
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Square
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Tensor
public import ReasLib.RingTheory.Localization.Away.Iterated.Equiv
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Base Change for Principal Module Localizations

This leaf identifies localization after extension of scalars with extension
of scalars after localization.  The comparison is linear over the target
principal-localization ring, which is the strength needed to base-change
principal-open module gluing data.

@stack 05EQ
-/

@[expose] public section

open CategoryTheory

universe u v

noncomputable section

namespace Localization.Away

variable {R S : Type u} [CommRing R] [CommRing S]

end Localization.Away

namespace ModuleCat.ExtendScalars

variable {R : Type u} [CommRing R]

/-- Extension of scalars from `R` to `Rₐ` is the canonical localization of
the underlying module away from `a`. -/
@[stacks 05EQ "principal module localization as scalar extension"]
noncomputable def awayIso (a : R) (M : ModuleCat.{v} R) :
    (ModuleCat.extendScalars
        (algebraMap R (Localization.Away a))).obj M ≅
      ModuleCat.of (Localization.Away a) (LocalizedModule.Away a M) :=
  tensorIso (R := R) (S := Localization.Away a) M ≪≫
    (LocalizedModule.equivTensorProduct
      (Submonoid.powers a) M).symm.toModuleIso

end ModuleCat.ExtendScalars

namespace LocalizedModule.Away

variable {R S : Type u} [CommRing R] [CommRing S]

end LocalizedModule.Away
