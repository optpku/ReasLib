/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.RingTheory.Extension.Cotangent.LocalizationAway
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.BaseChange
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.Canonical

/-!
# Localization away for naive cotangent complexes

This leaf owns the presentation-level comparison from the literal scalar
extension of a naive cotangent complex to the canonical naive cotangent
complex after localizing away from one element.  Its explicit tensor model is
kept as a normalized implementation layer.  The local tensor-product
instances fix the same ambient scalar structure as `BaseChange`; they remain
local to avoid global instance diamonds.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open scoped NaiveCotangent TensorProduct Algebra.TensorProduct.Right

universe u v

noncomputable section

namespace Algebra.Extension.NaiveCotangent.LocalizationAway

variable {R : Type u} {S T : Type v}
variable [CommRing R] [CommRing S] [CommRing T]
variable [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
variable {ι : Type v}

-- Local instance justification (instance diamond): the tensor-model maps use the same fixed
-- `Algebra.TensorProduct.Right` interpretation as `BaseChange`; this auxiliary commutation fact
-- must stay local to avoid a global competing scalar structure.
attribute [local instance] SMulCommClass.of_commMonoid

/-- The canonical away-localization presentation, reindexed into the ambient generator universe.
This explicit reindexing keeps composable presentations in one `ModuleCat` universe. -/
noncomputable def localizationGenerators (g : S) [IsLocalization.Away g T] :
    Algebra.Generators S T (ULift.{v} Unit) :=
  (Algebra.Generators.localizationAway (R := S) (S := T) g).reindex Equiv.ulift

end Algebra.Extension.NaiveCotangent.LocalizationAway

namespace Algebra.NaiveCotangent.LocalizationAway

variable {R : Type u} {S T : Type v}
variable [CommRing R] [CommRing S] [CommRing T]
variable [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]

end Algebra.NaiveCotangent.LocalizationAway
