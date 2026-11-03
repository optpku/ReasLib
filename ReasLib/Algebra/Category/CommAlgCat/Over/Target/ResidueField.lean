/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommAlgCat.Over.Target
public import ReasLib.RingTheory.LocalRing.ResidueField.Map
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Residue fields of maps to a field target

For an object over a field target, its structural map factors canonically
through the residue field at its kernel.  This leaf owns that factorization,
the analogous factorization of the base-to-target map, and their compatibility.
It does not assume that the object is etale or localized.

@stack 04GW
-/

universe u v

namespace CommAlgCat.Over.Target.ResidueField

variable {R : Type u} {T : Type v} [CommRing R] [Field T] [Algebra R T]

end CommAlgCat.Over.Target.ResidueField
