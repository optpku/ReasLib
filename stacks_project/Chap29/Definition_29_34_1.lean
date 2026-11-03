/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.Basic
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

/- Definition 29.34.1: a scheme morphism is smooth at a point exactly when there are compatible
affine neighborhoods on which the induced coordinate-ring homomorphism is smooth. -/

/- The global smoothness condition is equivalent to smoothness at every source point. -/

/- For affine source and target, standard smoothness is the standard-smooth condition on the
canonical global-sections ring homomorphism. -/

