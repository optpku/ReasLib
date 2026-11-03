/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalScheme.ChosenFppf.FormalAlgebraicSpace
import StacksCheckRecall

/-!
# Remark 87.11.4

Modulo size, and with terminal base `Spec(ℤ)`, the functor of points of an
EGA formal scheme is a fully faithful embedding into fppf sheaves, and lands
in formal algebraic spaces.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace AlgebraicGeometry.FormalScheme

/- Remark 87.11.4. Modulo set-theoretic issues encoded by a `Sch_α` site `h𝒮`
and a size bound `hsize`, and with terminal base `Spec(ℤ)` encoded by
`hS : IsTerminal (𝒮.toScheme.obj S)`, the functor of points
`sheafOfPoints 𝒮 S` is a fully faithful embedding of EGA formal schemes into
fppf sheaves. For any formal scheme `X`, an affine open covering yields affine
formal algebraic space charts `(sheafOfPoints 𝒮 S).obj Xᵢ` whose maps into
`(sheafOfPoints 𝒮 S).obj X` are representable open immersions, hence
`(sheafOfPoints 𝒮 S).obj X` is a formal algebraic space. Thus EGA formal
schemes are equivalent to a full subcategory of formal algebraic spaces, not
to all of them. -/

end AlgebraicGeometry.FormalScheme
