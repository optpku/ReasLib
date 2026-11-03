/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Extension.Cotangent.FlatBaseChange

/-!
# Cotangent invariance under source localization

This leaf records the source-localization specialization of first cotangent
homology invariance.  The corresponding Kähler-differential API belongs to
`ReasLib.RingTheory.Kaehler.Unramified`.
-/

@[expose] public section

universe u v w

namespace Algebra.H1Cotangent

variable {A : Type u} {Aₛ : Type v} {B : Type w}
variable [CommRing A] [CommRing Aₛ] [CommRing B]
variable [Algebra A B]

end Algebra.H1Cotangent
