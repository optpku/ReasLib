/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.AffineSpace

/-!
# Relative affine space over an algebraic space

Affine `n`-space over an algebraic space `X` over a scheme `S` is the fibre product
`X ×_S A^n_S`, realized as the binary product of functors of points.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

#check (AlgebraicGeometry.AlgebraicSpace.affineOfScheme :
  (n : Type u) → (S : Scheme.{u}) → AlgebraicSpace S)

end AlgebraicGeometry.AlgebraicSpace
