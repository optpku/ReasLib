/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.LocalRing.Pullback

/-!
# Dual-number algebra maps associated to derivations

A derivation defines an algebra map into dual numbers, whose pullback against
the constant inclusion is the diagonal of the derivation's kernel.
-/

public section

open TrivSqZeroExt
open scoped DualNumber

universe u v

namespace Derivation

variable {Λ : Type u} {R : Type v} [CommRing Λ] [CommRing R] [Algebra Λ R]

variable {k : Type v} [Field k] [Algebra Λ k]

end Derivation

namespace DualNumber

variable {Λ : Type u} {R : Type v} [CommRing Λ] [CommRing R] [Algebra Λ R]

end DualNumber
