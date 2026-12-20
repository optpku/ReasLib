/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.AlgebraicGeometry.Scheme.Gluing.DoubleAlong
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite

/-!
# The spectrum of a countable product of binary fields

This file constructs the spectrum of the countable product of copies of `ZMod 2` and the
scheme obtained by doubling a nonisolated point along its open complement.
-/

@[expose] public section

open CategoryTheory PrimeSpectrum
open scoped AlgebraicGeometry PrimeSpectrum

noncomputable section

namespace AlgebraicGeometry.BinarySequenceSpectrum

/-- The ring of binary sequences with pointwise operations. -/
@[stacks 03HY]
abbrev CoordinateRing :=
  ℕ → ZMod 2

/-- Binary sequences form a Boolean ring under pointwise operations. -/
instance instBooleanRingCoordinateRing : BooleanRing CoordinateRing :=
  { (inferInstance : Ring CoordinateRing) with
    isIdempotentElem := fun a ↦ by
      funext n
      let z := a n
      change z * z = z
      have hz : z.val = 0 ∨ z.val = 1 :=
        Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp (ZMod.val_lt z))
      rw [← ZMod.natCast_zmod_val z]
      rcases hz with hz | hz <;> simp [hz] }

/-- The affine spectrum of the ring of binary sequences. -/
@[stacks 03HY]
abbrev spectrum : Scheme :=
  Spec (CommRingCat.of CoordinateRing)

/-- Evaluation of a binary sequence at one coordinate. -/
@[stacks 03HY]
abbrev projection (n : ℕ) : CoordinateRing →+* ZMod 2 :=
  Pi.evalRingHom (fun _ : ℕ ↦ ZMod 2) n

/-- The point of the binary-sequence spectrum induced by evaluation at one coordinate. -/
@[stacks 03HY]
def projectionPoint (n : ℕ) : PrimeSpectrum CoordinateRing :=
  PrimeSpectrum.comap (projection n) (IsLocalRing.closedPoint (ZMod 2))

namespace DoubleAlong

/-- The open complement of a closed point in the binary-sequence spectrum. -/
@[stacks 03HY]
def puncturedOpen (x : spectrum) (hx : IsClosed ({x} : Set spectrum)) : spectrum.Opens :=
  ⟨({x} : Set spectrum)ᶜ, hx.isOpen_compl⟩

end DoubleAlong

end AlgebraicGeometry.BinarySequenceSpectrum
