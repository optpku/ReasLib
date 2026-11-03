/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Curve.NonScheme

/-!
# A family of curves whose total space is not a scheme
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 110.67.1: there exists a field `k` and a family of curves
`X ⟶ affineLine (Spec (CommRingCat.of k))` such that `X` is not a scheme. -/

