/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.FieldTheory.Separable.FormallySmooth
public import ReasLib.RingTheory.Kaehler.Conormal
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Conormal maps for separable residue fields

This leaf is the field-theory bridge from Stacks-project separability of a
residue-field extension to the generic formally-smooth conormal API.

@stack 00TU
-/

@[expose] public section

universe u v

namespace Algebra.IsSeparableOver.Conormal

variable {k : Type u} {A : Type v}
variable [Field k] [CommRing A] [Algebra k A] [IsLocalRing A]

end Algebra.IsSeparableOver.Conormal
