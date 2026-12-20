/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.LocalProperties.Basic
public import Mathlib.RingTheory.LocalProperties.Reduced
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.RingHom.Fiber.Map

@[expose] public section

/-!
# Basic Fiber Properties of Ring Homomorphisms

The reduced-fibers property requires every residue-field fiber of a
commutative-ring homomorphism to be reduced. A bound on fiber dimension
requires every such fiber to have Krull dimension at most the specified
natural number.
-/

universe u v

namespace RingHom

section

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A]

/-- A ring map has reduced fibers when every residue-field fiber over a prime
of its source is reduced. -/
@[stacks 01SX "(3)"]
def HasReducedFibers (phi : R →+* A) : Prop :=
  forall p : PrimeSpectrum R, IsReduced (phi.Fiber p.asIdeal)

/-- A ring map has fibers of Krull dimension at most `n` when every
residue-field fiber over a prime of its source has that bound. -/
@[stacks 01SX "(4)"]
def FibersKrullDimLE (n : Nat) (phi : R →+* A) : Prop :=
  forall p : PrimeSpectrum R, Ring.KrullDimLE n (phi.Fiber p.asIdeal)

namespace HasReducedFibers

end HasReducedFibers

namespace FibersKrullDimLE

end FibersKrullDimLE

end

section

variable {R A : Type u} [CommRing R] [CommRing A]

namespace HasReducedFibers

end HasReducedFibers

namespace FibersKrullDimLE

end FibersKrullDimLE

end

end RingHom
