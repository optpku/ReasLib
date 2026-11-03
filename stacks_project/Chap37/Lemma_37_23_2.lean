/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RelativeRegularImmersion.Slicing

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

/- Lemma 37.23.2: a regular sequence in the fibre stalk of a morphism that is
locally of finite presentation and flat at `x` lifts on an affine neighbourhood
to equations for a regular immersion that is flat and locally of finite
presentation over the base, and remains regular after every base change. -/

