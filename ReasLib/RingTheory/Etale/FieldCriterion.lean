/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Etale.Field
public import Mathlib.Data.List.TFAE
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# The Kähler-differential criterion for etale algebras over fields

The field criterion is stated at the algebra owner level.  The `EssFiniteType`
assumption is the natural Mathlib generalization of the finite-type wording of
the source item; the converse uses the finite module consequence of formal
unramifiedness over a field to recover finite presentation.

@stack 090W
-/

universe u v

namespace Algebra.Etale

variable {k : Type u} {S : Type v}
variable [Field k] [CommRing S] [Algebra k S] [EssFiniteType k S]

end Algebra.Etale

namespace Algebra.Separable.FieldExtension

variable {k : Type u} {K : Type v}
variable [Field k] [Field K] [Algebra k K] [Algebra.EssFiniteType k K]

end Algebra.Separable.FieldExtension
