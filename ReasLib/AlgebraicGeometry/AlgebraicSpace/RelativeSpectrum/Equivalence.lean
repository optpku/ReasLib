/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine.Over
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine.Qcqs
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Algebra.Pushforward
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Algebra.Pullback

/-!
# Affine algebraic spaces and quasi-coherent algebras

Pushforward of structure sheaves defines a contravariant functor on algebraic
spaces affine over a fixed algebraic space. This functor is an anti-equivalence
compatible with arbitrary base change.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.AffineMorphismOver

end AlgebraicGeometry.AlgebraicSpace.AffineMorphismOver
