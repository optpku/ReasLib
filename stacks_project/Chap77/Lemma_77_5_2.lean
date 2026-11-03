/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Flat.EtaleProjectiveCover
import StacksCheckRecall

/-!
# Affine étale covers with projective sections along a fibre

If a morphism of algebraic spaces is of finite presentation and a finitely presented
module is flat at every point of a fibre, then after affine étale refinements covering
that fibre the pulled-back global sections are projective over the refined base.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

/- Lemma 77.5.2: Let `S` be a scheme. Let `f : X ⟶ Y` be a morphism of algebraic
spaces over `S`. Let `F` be a quasi-coherent sheaf on `X`. Let `y : Points Y`.
Assume that `f` is of finite presentation, `F` is of finite presentation, and `F`
is flat over `Y` at every point of the fibre `fiberOver f y`. Then there
exists a commutative étale square covering that fibre by affine algebraic spaces
`X'` and `Y'`, together with a point of `Y'` mapping to `y`, such that
`Γ(X', g^* F)` is a projective `Γ(Y', ⊤)`-module. -/

end AlgebraicGeometry.AlgebraicSpace.Modules
