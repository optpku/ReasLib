/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Curve.Predeformation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Curve.Tangent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Spaces.FpFlatProper.FiniteDimensional

/-!
# Finite-dimensional deformation spaces of curves

The RS* tangent and infinitesimal spaces of a curve over a field are finite dimensional. The Artin spaces have the
same finiteness property over a locally Noetherian base, with a field finite as
a module over its chosen affine chart and a locally finite-type field point.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Spaces
open AlgebraicGeometry.AlgebraicSpace.Spaces.Curves
open ArtinianLocalAlgCat

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Spaces
namespace Curves

end Curves
end AlgebraicGeometry.AlgebraicSpace.Spaces
