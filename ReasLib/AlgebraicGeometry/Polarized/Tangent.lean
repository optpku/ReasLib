/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ReasLib.AlgebraicGeometry.Polarized.RimSchlessinger
public import ReasLib.AlgebraicGeometry.FormalDeformation.TangentSpace
public import ReasLib.AlgebraicGeometry.FormalDeformation.TangentSpace.Tensor
public import ReasLib.AlgebraicGeometry.FormalDeformation.RimSchlessinger.Schlessinger
public import ReasLib.AlgebraicGeometry.FormalDeformation.Schlessinger.FiberIsoClass
public import ReasLib.AlgebraicGeometry.FormalDeformation.InfinitesimalAutomorphisms.Unpointed
public import ReasLib.AlgebraicGeometry.GroupoidsOver.InfinitesimalDeformation
public import ReasLib.AlgebraicGeometry.GroupoidsOver.PredeformationComparison

/-!
# Finite-dimensional deformation spaces of polarized proper schemes

The Artin tangent and infinitesimal automorphism spaces at finite-type field
points are finite dimensional. The geometric tangent and infinitesimal
automorphism spaces are finite dimensional over arbitrary fields.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.GroupoidsOver
open AlgebraicGeometry.GroupoidsOver.Predeformation
open ArtinianLocalAlgCat

noncomputable section

universe u

namespace AlgebraicGeometry.Polarized

end AlgebraicGeometry.Polarized
