/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.Opposite
public import ReasLib.AlgebraicTopology.DoldKan.DegenerateComplex.Projection
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products

/-!
# Degenerate cochain complexes of cosimplicial objects

The degenerate cochain complex is obtained by applying the simplicial degenerate-complex
construction in the opposite category.  This leaf owns the functor and its canonical inclusion
into the alternating coface complex.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicTopology
open AlgebraicTopology.DoldKan

noncomputable section

universe u v

namespace CategoryTheory.CosimplicialObject

variable {A : Type u} [Category.{v} A] [Preadditive A]
variable [HasZeroObject Aᵒᵖ] [HasBinaryCoproducts Aᵒᵖ] [HasImages Aᵒᵖ]

namespace degenerateCochainComplex

namespace opposite

end opposite

namespace ι

end ι

namespace ρ

end ρ

end degenerateCochainComplex

end CategoryTheory.CosimplicialObject
