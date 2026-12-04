/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Spec
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Topology.Algebra.Ring.Basic
public import ReasLib.AlgebraicGeometry.LocallyTopologicallyRingedSpace
public import ReasLib.AlgebraicGeometry.FormalSpectrum.OpenPrime
public import ReasLib.RingTheory.Topology.Adic.Complete


/-!
# Imports for the formal spectrum structure sheaf

This module re-exports the affine scheme structure sheaf, open prime ideals,
and the theory of complete admissible and adic rings. It also exports locally
topologically ringed spaces, whose sheaves take values in topological
commutative rings and whose underlying ring stalks are local.
-/

@[expose] public section

universe u

noncomputable section

open CategoryTheory Opposite TopCat Topology TopologicalSpace
open AlgebraicGeometry.Spec (structureSheaf)

namespace AlgebraicGeometry.FormalSpectrum

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]

end AlgebraicGeometry.FormalSpectrum
