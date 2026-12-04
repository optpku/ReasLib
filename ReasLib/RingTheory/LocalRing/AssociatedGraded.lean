/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Ideal.AssociatedGraded.Basic

/-!
# Associated graded rings and cotangent spaces

This module re-exports the associated graded ring of an ideal, constructed as a
quotient of the Rees algebra, and the associated graded module of the ideal-adic
filtration. It also re-exports Mathlib's cotangent module `I / I^2`, which gives the
cotangent space when `I` is the maximal ideal of a local ring.
-/

@[expose] public section

universe u

open IsLocalRing
open Ideal.AssociatedGraded

namespace IsLocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

end IsLocalRing
