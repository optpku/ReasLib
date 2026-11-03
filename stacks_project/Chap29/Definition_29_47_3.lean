/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Seminormal
import StacksCheckRecall

@[expose] public section

open scoped AlgebraicGeometry

universe u

variable (X : AlgebraicGeometry.Scheme.{u})

/- Definition 29.47.3 (1): a scheme is seminormal when every point has an
affine open neighbourhood whose section ring is seminormal. -/
@[stacks 0EUN] #check (AlgebraicGeometry.Scheme.Seminormal X : Prop)

/- Definition 29.47.3 (2): a scheme is absolutely weakly normal when every
point has an affine open neighbourhood whose section ring is absolutely weakly
normal. -/
@[stacks 0EUN] #check (AlgebraicGeometry.Scheme.AbsolutelyWeaklyNormal X : Prop)

