/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Spec
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Algebra.Ring.TransferInstance
public import Mathlib.Topology.Algebra.Ring.Basic
public import ReasLib.AlgebraicGeometry.LocallyTopologicallyRingedSpace
public import ReasLib.AlgebraicGeometry.FormalSpectrum.OpenPrime
public import ReasLib.RingTheory.Topology.WeakIdealBasis

/-!
# Open primes and weak ideals of definition

This module re-exports the subspace of the prime spectrum consisting of open prime
ideals and the neighborhood-basis module for weak ideals of definition. It also
re-exports locally topologically ringed spaces, whose sheaves take values in
topological commutative rings and whose underlying ring stalks are local.
-/

@[expose] public section

universe u

noncomputable section

open CategoryTheory Opposite TopCat Topology TopologicalSpace
open AlgebraicGeometry.Spec (structureSheaf)

namespace AlgebraicGeometry.McQuillan.FormalSpectrum

namespace OpenPrime

variable {A : Type u} [CommRing A] [TopologicalSpace A]

end OpenPrime

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
variable {T : Type u} [TopologicalSpace T]
variable (e : T ≃ₜ AlgebraicGeometry.FormalSpectrum.OpenPrime A)

end AlgebraicGeometry.McQuillan.FormalSpectrum

namespace AlgebraicGeometry.McQuillan

end AlgebraicGeometry.McQuillan
