/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Smooth.SourceLocus
import StacksCheckRecall

/-!
# Largest open subspace on which a morphism of algebraic spaces is smooth

There is a largest open subspace of the source on which a morphism of algebraic
spaces is smooth, and formation of this open commutes with cartesian base change
along morphisms that are flat and locally of finite presentation, and along
flat morphisms when the original morphism is locally of finite presentation.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace
open CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 67.37.9: Every morphism of algebraic spaces has a largest open source
subspace on which it is smooth. Its formation commutes with flat base change
locally of finite presentation, and with flat base change when the original
morphism is locally of finite presentation. -/

end AlgebraicGeometry.AlgebraicSpace
