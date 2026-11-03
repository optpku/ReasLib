/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChosenFppf.Separation
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.Basic

/-!
# Separated formal algebraic spaces

A formal algebraic space is separated when maps from sheafified affine
representables have affine fibre product and the induced section tensor
`Γ(U, ⊤) ⊗[ℤ] Γ(V, ⊤) →+* Γ(W, ⊤)` is surjective.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology
open AlgebraicGeometry.ChosenBigFppfSite
open scoped TensorProduct

noncomputable section

universe u v

namespace AlgebraicGeometry

namespace IsSeparatedFormalAlgebraicSpace

end IsSeparatedFormalAlgebraicSpace

end AlgebraicGeometry
