/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupScheme.AffineOpen
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits

universe u

/- Lemma 39.7.13: if `k` is algebraically closed, `G` is a Jacobson group scheme over `k`
whose closed points are `k`-rational, and `T = Spec(A)` for a directed colimit `A` of finite
products of copies of `k`, then the range of every `k`-morphism `T ⟶ G` lies in an affine open
of `G`. -/

