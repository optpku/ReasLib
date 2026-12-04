/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Correspondence.Chow
public import ReasLib.AlgebraicGeometry.Correspondence.Graph

/-!
# Imports for the category of Chow correspondences

This module re-exports the Chow correspondence constructions over a field,
including their grading and the maps for composing correspondences. It also
brings in the graph correspondence imports, which relate morphisms of schemes
over the field to classes on products.
-/

@[expose] public section

open CategoryTheory hiding Category
open CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Correspondence

variable {k : Type u} [Field k]

namespace Category

end Category

end AlgebraicGeometry.Correspondence
