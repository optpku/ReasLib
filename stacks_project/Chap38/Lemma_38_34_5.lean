/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Cover.H.Refinement
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.SemiRepresentableFamily.Over

universe u v

/- Lemma 38.34.5: an h covering of an affine scheme admits a finite affine refinement
arising from a proper surjective morphism of finite presentation. -/

