/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.Sections
import StacksCheckRecall

/-!
# Lemma 61.25.5

If `i : Z ⟶ X` is a closed immersion and `U` is an affine weakly contractible
object of `X.ProEt` whose points all specialize into `U ×_X Z`, then inverse
image along `smallProetalePullback i` identifies sections of abelian sheaves.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.ProEt
open Opposite

universe u

/- Lemma 61.25.5: inverse image along a closed immersion preserves sections on
affine weakly contractible pro-étale objects whose points specialize into the
base change. -/

