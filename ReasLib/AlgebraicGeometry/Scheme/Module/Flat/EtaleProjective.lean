/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Etale.Neighborhood.Square
public import ReasLib.AlgebraicGeometry.Scheme.Module.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections
public import Mathlib.Algebra.Module.Projective

/-!
# Étale refinement squares and projective modules

This module re-exports pointed elementary étale refinement squares together
with relative flatness of scheme modules, their section modules, and projectivity
for modules over rings. A refinement square relates an étale neighborhood of a
source point to one of its image by a point-preserving map over the scheme morphism.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

end AlgebraicGeometry.Scheme.Modules
