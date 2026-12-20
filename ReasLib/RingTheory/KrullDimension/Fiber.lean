/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.KrullDimension.Fiber.MinimalPrime
public import ReasLib.RingTheory.RingHom.Fiber.Local

@[expose] public section

/-!
# Krull dimension of local fibers

These statements compare a localization at a point of a ring map with the
local ring of the corresponding residue-field fiber.

@stack 00P2
@stack 00OL
@stack 00OM
@stack 0CWE
-/

universe u v

namespace RingHom

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

/-- The height defect of a prime along a ring map is the height of its contraction minus its own
height.  For a surjective presentation, this is the local codimension contributed by the
presentation kernel. -/
@[stacks 00P2 "prime height-defect support"]
noncomputable def primeHeightDefect (f : R →+* S) (q : PrimeSpectrum S) : ℕ∞ :=
  (PrimeSpectrum.comap f q).asIdeal.height - q.asIdeal.height

end RingHom

namespace Algebra.Fiber

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/- The finite-algebra zero-dimensionality statement is independent of any
   presentation or dimension comparison theorem, so it is owned at the
   local-fiber dimension layer. -/

end Algebra.Fiber
