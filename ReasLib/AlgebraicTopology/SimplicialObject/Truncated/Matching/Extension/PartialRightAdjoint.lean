/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Matching.Extension.UniversalProperty
public import ReasLib.CategoryTheory.Adjunction.Representability

/-!
@stack 0187

# One-step matching extensions and the partial right adjoint

Representability of matching face families gives the source of the partial right adjoint to
one-step truncation. Every concrete extension is canonically isomorphic to the selected object.
-/

@[expose] public section

open CategoryTheory Opposite
open SimplexCategory.Truncated
open scoped Simplicial SimplexCategory.Truncated

noncomputable section

universe v u

namespace CategoryTheory.SimplicialObject.Truncated

variable {C : Type u} [Category.{v} C]

namespace matching.FaceFamily

namespace partialRightAdjoint

end partialRightAdjoint

end matching.FaceFamily

namespace matching.Extension.partialRightAdjoint

end matching.Extension.partialRightAdjoint

end CategoryTheory.SimplicialObject.Truncated
