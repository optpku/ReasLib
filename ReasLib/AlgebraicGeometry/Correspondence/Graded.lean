/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Graded
public import ReasLib.AlgebraicGeometry.Correspondence.Chow
public import ReasLib.AlgebraicGeometry.Correspondence.Graph

/-!
# Imports for graded Chow correspondences

This module re-exports the graded linear category interface alongside the
Chow and graph correspondence imports over a field. In the graded category
interface, Hom modules decompose by degree, identities have degree zero,
and composition adds degrees.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry DirectSum TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.Correspondence

variable {k : Type u} [Field k]

namespace Graded

end Graded

end AlgebraicGeometry.Correspondence
