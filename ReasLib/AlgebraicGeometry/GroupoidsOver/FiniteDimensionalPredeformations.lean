/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Basic
public import ReasLib.AlgebraicGeometry.FormalDeformation.Predeformation.Projection
public import ReasLib.AlgebraicGeometry.FormalDeformation.InfinitesimalAutomorphisms.Unpointed
public import ReasLib.AlgebraicGeometry.FormalDeformation.TangentSpace.DualNumber

/-!
# Finite-dimensional tangent and infinitesimal automorphism spaces

A category fibred in groupoids over a locally
Noetherian scheme has finite-dimensional tangent and infinitesimal automorphism
spaces at every finite-type residue object.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry ArtinianLocalAlgCat
open AlgebraicGeometry.GroupoidsOver.Predeformation

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

namespace HasFiniteDimensionalPredeformations

end HasFiniteDimensionalPredeformations

end AlgebraicGeometry.GroupoidsOver
