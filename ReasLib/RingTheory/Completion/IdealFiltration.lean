/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Noetherian.Defs
public import ReasLib.RingTheory.Completion.LocalRing

/-!
# Maximal-adic cofinality after quotient by an intersection

If `J` is an antitone family of ideals of a Noetherian complete local ring containing
the corresponding maximal-adic powers, then the images of `J n` on the quotient by
`⨅ i, J i` are cofinal with the powers of the image of the maximal ideal.
-/

@[expose] public section

open IsLocalRing

universe u

namespace IsCompleteLocalRing

variable {R : Type u} [CommRing R] [IsNoetherianRing R] [IsCompleteLocalRing R]

end IsCompleteLocalRing
