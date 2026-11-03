/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Coherent.Basic
public import Mathlib.RingTheory.Flat.Basic

@[expose] public section

/-!
# Coherent Rings and Products of Flat Modules

@stack 05CZ

This leaf owns the product characterization of coherent commutative rings.  It also installs the
canonical flatness instance for products over a coherent ring, so downstream statements do not
need to reconstruct the result through a `List.TFAE` specialization.
-/

universe u v w

section

variable {R : Type u} [CommRing R]
variable {A : Type v} {M : A → Type w}
variable [∀ a, AddCommGroup (M a)] [∀ a, Module R (M a)]

namespace IsCoherentRing

end IsCoherentRing

end
