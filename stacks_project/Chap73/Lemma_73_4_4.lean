/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.AlgebraicSpace.Cover.Smooth.EtaleRefinement

/-!
# Étale refinements of smooth coverings of algebraic spaces

Every smooth covering family of an algebraic space admits an étale covering
that refines it.
-/

open CategoryTheory
open CategoryTheory.SemiRepresentableFamily.Over
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u v

/- Lemma 73.4.4: let `S` be a scheme and let `X` be an algebraic space over
`S`. If `{X_i ⟶ X}` is a smooth covering of `X`, then there exists an étale
covering `{U_j ⟶ X}` of `X` which refines `{X_i ⟶ X}`. -/

