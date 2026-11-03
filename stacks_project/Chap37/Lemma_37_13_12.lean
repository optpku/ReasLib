/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.Cancellation
import StacksCheckRecall

open CategoryTheory

universe u

/- Lemma 37.13.12: for scheme morphisms `f : X ⟶ Y` and `g : Y ⟶ Z`, smoothness of
the composite and étaleness of `g` imply smoothness of `f`. -/

