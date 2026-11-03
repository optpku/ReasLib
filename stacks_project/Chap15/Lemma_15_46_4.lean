/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.RingTheory.Kaehler.CharP.Subfield.DirectedIntersection
public import ReasLib.FieldTheory.Frobenius.FiniteExtension

/-!
# Lemma 15.46.4

@stack 07P4

The chapter entry is a source-facing check block.  The reusable Kähler and finite-extension
statements live in their mathematical owners, with the chapter notation and proof scaffolding
kept out of the shared layer.
-/

@[expose] public section

universe u v w

variable {p : ℕ} [Fact p.Prime]
variable {K : Type u} [Field K] [CharP K p]

/- @stack 07P4 -/

section FiniteExtension

variable {L : Type w} [Field L] [Algebra K L] [FiniteDimensional K L] [CharP L p]

/- @stack 07P4 -/

end FiniteExtension

#check @FieldExtension.Frobenius.compositumMap

#check @FieldExtension.Frobenius.compositum_toSubfield_eq_compositumMap

end
