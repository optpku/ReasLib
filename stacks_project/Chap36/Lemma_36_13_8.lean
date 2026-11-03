/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Extension

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits RingedSpace.Hom.IsFlat

noncomputable section

universe u

/- Lemma 36.13.8: if `F` is a perfect derived module on a quasi-compact open
subscheme of an affine scheme, then `F ⊞ F⟦1⟧` is the restriction of a perfect derived
module on the ambient scheme. -/

