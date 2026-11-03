/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.EtaleCohomology.GabberH0
import StacksCheckRecall

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

/- Lemma 59.82.2: if `X` is qcqs, `i : Z ⟶ X` is a closed immersion, Zariski global
sections restrict bijectively along `i`, and this persists after any finite base
change `X' ⟶ X` for `Z ×_X X' ⟶ X'`, then étale global sections of any sheaf of
sets on `X_étale` identify with those of `i_small⁻¹ F` on `Z`. -/

