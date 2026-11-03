/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.Pure
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Finiteness.Projective.Flat
public import ReasLib.RingTheory.Finiteness.Quotient

/-!
# Projective Quotients by Pure Ideals

This leaf combines the canonical flatness meaning of `Ideal.Pure` with the
finite-presentation criterion for ideal quotients and the finite-projective
criterion. It is independent of any particular source-chapter application.
-/

@[expose] public section

universe u

namespace Ideal.Pure

variable {R : Type u} [CommRing R]

end Ideal.Pure
