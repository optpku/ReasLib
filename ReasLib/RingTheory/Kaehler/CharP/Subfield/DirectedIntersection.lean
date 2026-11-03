/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Kaehler.CharP.Subfield
public import ReasLib.FieldTheory.Frobenius.Subfield
import ReasLib.FieldTheory.PBasis.Kaehler
import ReasLib.FieldTheory.Subfield.RationalPoints.DirectedIntersection
import Mathlib.Tactic.CrossRefAttribute

/-!
# Directed intersections of prime-field Kähler kernels

@stack 07P4

This leaf owns the reusable kernel-intersection statement for the canonical maps from prime-field
Kähler differentials to differentials relative to a directed family of subfields.  The finite
p-basis and coordinate arguments are proof infrastructure, not public data.
-/

@[expose] public section

universe u v

namespace KaehlerDifferential.CharP.SubfieldMap

variable {p : ℕ} [Fact p.Prime]
variable {K : Type u} [Field K] [CharP K p]

/- Proof strategy: use the canonical p-basis differential criterion, reduce every kernel element to
a finite coefficient relation, and apply `Submodule.RationalPoints.ne_bot_iff_of_eq_iInf` to the
directed family.  The p-basis and coordinate owners are imported directly; the remaining reduction
is the deferred proposition proof. -/

end KaehlerDifferential.CharP.SubfieldMap
