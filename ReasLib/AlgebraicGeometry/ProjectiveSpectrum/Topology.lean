/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
public import Mathlib.Topology.Irreducible

/-!
# Zariski topology and irreducibility on the projective spectrum

This module re-exports the Zariski topology on the projective spectrum, with its zero loci,
vanishing ideals, and basic opens. It also re-exports the general theory of irreducible
subsets and irreducible components in topological spaces.
-/

@[expose] public section

universe u v

namespace ProjectiveSpectrum

variable {A : Type u} {σ : Type v}
variable [CommRing A] [SetLike σ A] [AddSubmonoidClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

end ProjectiveSpectrum
