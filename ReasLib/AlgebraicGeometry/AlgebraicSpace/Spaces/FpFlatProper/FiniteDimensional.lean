/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ReasLib.AlgebraicGeometry.FormalDeformation.TangentSpace.Tensor
public import ReasLib.AlgebraicGeometry.FormalDeformation.Schlessinger.FiberIsoClass
public import ReasLib.AlgebraicGeometry.FormalDeformation.RimSchlessinger.Schlessinger
public import ReasLib.AlgebraicGeometry.FormalDeformation.InfinitesimalAutomorphisms.Unpointed
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Spaces.FpFlatProper.Predeformation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Spaces.FpFlatProper.Tangent

/-!
# Finite-dimensional deformation spaces of proper flat algebraic spaces

The RS* tangent and infinitesimal spaces of a finite-presentation, flat, proper
algebraic space over a field are finite dimensional. The Artin spaces have the
same finiteness property over a locally Noetherian base, with a field finite as
a module over its chosen affine chart and a locally finite-type field point.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Spaces
open AlgebraicGeometry.AlgebraicSpace.Spaces.FpFlatProperGroupoids
open ArtinianLocalAlgCat

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Spaces
namespace FpFlatProperGroupoids

end FpFlatProperGroupoids
end AlgebraicGeometry.AlgebraicSpace.Spaces
