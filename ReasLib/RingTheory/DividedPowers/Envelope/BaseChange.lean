/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Algebra.Algebra.RestrictScalars
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import ReasLib.Algebra.Category.ModuleCat.Tor.Notation
public import ReasLib.RingTheory.Algebra.TensorProduct.RightAlgebra
public import ReasLib.RingTheory.DividedPowers.Envelope.Universal

/-!
# Imports for base change of divided-power envelopes

This module re-exports relative divided-power envelope diagrams and the algebraic
tools for studying their base change. The imports cover ideal quotients, flat ring
maps, tensor products with the right-factor algebra action, and the module category
with its projective objects and `Tor` notation.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct Algebra.TensorProduct.Right

universe u

namespace DividedPowerEnvelope

end DividedPowerEnvelope
