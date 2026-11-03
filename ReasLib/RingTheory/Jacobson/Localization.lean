/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Jacobson.Noetherian

/-!
# Jacobson away localizations

An away localization at an element of the Jacobson radical of a Noetherian ring is a
Jacobson ring. The formulation with an arbitrary localization target is the reusable owner;
`Localization.Away f` is its canonical specialization.
-/

@[expose] public section

universe u v

namespace IsJacobsonRing

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

end IsJacobsonRing
