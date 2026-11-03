/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.GradedPieces.BaseChange
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.TwistCohomology
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Module.Associated.Functorial
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cech.FMap

/-!
# Naturality of projective-space twist cohomology

The standard cohomology descriptions of twisting sheaves are compatible with coefficient
homomorphisms and with multiplication by homogeneous polynomials.  The compatibility predicates
record the canonical Čech and cohomology maps together with one coherent family of the standard
identifications.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveSpace.twistingSheaf

variable {R R' : Type u} [CommRing R] [CommRing R']

end AlgebraicGeometry.ProjectiveSpace.twistingSheaf
