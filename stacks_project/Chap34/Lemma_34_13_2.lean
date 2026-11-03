/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Extension.Standard.Descent
import StacksCheckRecall

/-!
# Lemma 34.13.2

Standard finite-affine covers, their refinements, and equality of refinements
descend along directed inverse limits of affine schemes.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

noncomputable section

/- Lemma 34.13.2 (1): a standard cover of an affine directed limit descends
to a standard cover at one of the affine stages. -/

/- Lemma 34.13.2 (2): a refinement between the canonical limit pullbacks of
two standard covers descends to their canonical pullbacks at a later stage. -/

/- Lemma 34.13.2 (3): equality of two refinements after pullback to the limit
is detected after pullback to some later affine stage. -/

