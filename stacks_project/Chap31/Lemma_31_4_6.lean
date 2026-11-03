/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.EmbeddedPoints.Quotient

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open Set TopologicalSpace
open scoped AlgebraicGeometry

universe u

/- Lemma 31.4.6: a coherent module on a locally Noetherian scheme has a maximal coherent
nowhere-dense subobject whose quotient has the same support, has no embedded associated
points, and agrees with the original module on a suitable dense open. -/

