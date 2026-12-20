/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.RingHom.PurelyInseparable
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.RingHom.BaseChange

/-!
# Purely inseparable residue-field extensions

This leaf owns the pointwise residue-field predicate for a ring homomorphism.  The
predicate is independent of a particular chapter proof; chapter entries only package
the hypotheses needed for a source-facing theorem.
-/

@[expose] public section

open PrimeSpectrum
open scoped TensorProduct

universe u v w

namespace RingHom

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

namespace ResidueField

/-- The residue-field map at a target prime is purely inseparable over its contracted prime. -/
@[stacks 0BRB "pointwise residue-field criterion"]
def IsPurelyInseparableAt (f : R →+* S) (q : PrimeSpectrum S) : Prop :=
  (Ideal.ResidueField.map (PrimeSpectrum.comap f q).asIdeal q.asIdeal f rfl).IsPurelyInseparable

namespace IsPurelyInseparableAt

end IsPurelyInseparableAt

/-- A ring homomorphism has purely inseparable residue-field maps at every target prime. -/
@[stacks 0BRB "purely inseparable residue-field maps"]
def MapsPurelyInseparable (f : R →+* S) : Prop :=
  ∀ q : PrimeSpectrum S, ResidueField.IsPurelyInseparableAt f q

namespace MapsPurelyInseparable

/-- The bundled predicate evaluated at a target prime. -/
theorem atPrime
    {f : R →+* S} (h : ResidueField.MapsPurelyInseparable f) (q : PrimeSpectrum S) :
    ResidueField.IsPurelyInseparableAt f q := h q

namespace BaseChange

end BaseChange

end MapsPurelyInseparable

end ResidueField

end RingHom
