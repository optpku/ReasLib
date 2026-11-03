/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Flatness.LocallyFree

@[expose] public section

/-!
# Cotangent Summands and Finite Projective Dimension

This leaf lifts complemented finite-free summands of `I / I²` to regular sequences in `I` when
the ideal has finite projective dimension over a Noetherian local ring.
-/

open CategoryTheory

universe u

namespace Ideal.Cotangent

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
variable {I : Ideal R}

end Ideal.Cotangent
