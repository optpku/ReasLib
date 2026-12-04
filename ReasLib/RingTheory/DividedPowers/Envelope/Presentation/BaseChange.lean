/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DividedPowers.Envelope.Presentation
public import ReasLib.RingTheory.Algebra.TensorProduct.RightAlgebra
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.RingHom.Flat

/-!
# Base change for divided-power envelope presentations

This module re-exports the envelope presentation imports alongside tensor-product maps,
ideal quotients, and flat ring homomorphisms. It also makes available the scope for the
algebra action from the right tensor factor.
-/

public section

open scoped TensorProduct Algebra.TensorProduct.Right

universe u v

namespace DividedPowerEnvelope

variable {B B' : Type u} [CommRing B] [CommRing B'] [Algebra B B']
  {I J : Ideal B} (γ : DividedPowers I)
  (hIJ : Ideal.map (RingHom.id B) I ≤ J)
  (E : DividedPowerEnvelope I γ (RingHom.id B) J hIJ)
  
  {ι : Type v} (f : ι → B) (hf : ∀ i, f i ∈ J)
  (hgen : J = I + Ideal.span (Set.range f))

variable {I' : Ideal B'} (γ' : DividedPowers I')
  (hγ : DividedPowers.IsDPMorphism γ γ' (algebraMap B B'))

variable [Algebra B E.D] (hbase : algebraMap B E.D = E.toD)

end DividedPowerEnvelope
