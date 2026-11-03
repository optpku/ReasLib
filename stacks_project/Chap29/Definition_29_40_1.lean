/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.QuasiProjective
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open scoped AlgebraicGeometry

universe u

/-!
# Definition 29.40.1

The reusable quasi-projective-morphism owners are maintained in
`ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.QuasiProjective`.
-/

/- Definition 29.40.1: A morphism is quasi-projective when it is of finite type and admits a
relatively ample invertible module. -/

