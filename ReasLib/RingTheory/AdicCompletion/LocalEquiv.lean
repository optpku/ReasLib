/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.AdicCompletion.LocalMap
public import ReasLib.RingTheory.LocalRing.Equiv

@[expose] public section

/-!
# Maximal-ideal completions under local ring equivalences

This file owns the equivalence-level functoriality of maximal-ideal completion.  The underlying
map is always `AdicCompletion.mapLocal`; no quotient-stage presentation is exposed to consumers.
-/

noncomputable section

open IsLocalRing

namespace AdicCompletion

universe u v

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B]
variable [IsLocalRing A] [IsLocalRing B]

end AdicCompletion
