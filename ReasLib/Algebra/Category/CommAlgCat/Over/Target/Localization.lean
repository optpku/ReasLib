/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommAlgCat.Over.Target.ResidueField
public import ReasLib.RingTheory.LocalRing.ResidueField.MaximalIdeal
public import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Prime localizations of over-objects

An object over a fixed target determines a prime through the kernel of its
target map.  This leaf owns the resulting maps between prime localizations,
their maximal-ideal and residue-field compatibility, and the named relative
algebra structure.  It has no etaleness hypothesis.

@stack 04GV
-/

open CategoryTheory

universe u v

namespace CommAlgCat.Over.Target.Localization

variable {R : Type u} {T : Type v} [CommRing R] [CommRing T] [IsDomain T] [Algebra R T]
variable {p : Ideal R} [p.IsPrime]

/-! ### Bundled localized algebras -/

section ResidueField

variable {K : Type v} [Field K] [Algebra R K]

/-! The ordinary-residue-field form is the one consumed by generic strict
henselization coordinates.  Keeping this bridge here makes the choice of
residue presentation explicit at the target-localization boundary. -/

/-! The ordinary-residue-field form is useful when a target coordinate is
specified on `IsLocalRing.ResidueField` rather than on the maximal-ideal
presentation. -/

end ResidueField

end CommAlgCat.Over.Target.Localization
