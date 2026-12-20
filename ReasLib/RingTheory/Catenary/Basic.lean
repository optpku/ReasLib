/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Topology.Catenary

@[expose] public section

/-!
# Catenary Rings

Ring catenarity is catenarity of the prime spectrum and is invariant under
ring equivalence.
-/

universe u v

section

variable {R : Type u} [CommRing R]

/-- A commutative ring is catenary when its prime spectrum is a catenary topological space. -/
abbrev IsCatenaryRing (R : Type u) [CommRing R] : Prop :=
  TopologicalSpace.CatenarySpace (PrimeSpectrum R)

end
