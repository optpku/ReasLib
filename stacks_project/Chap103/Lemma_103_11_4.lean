/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.Leray
import StacksCheckRecall

/-! # Quasi-coherent Leray spectral sequence for algebraic stacks -/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped Bicategory

universe u

/- Lemma 103.11.4: A quasi-compact quasi-separated morphism of algebraic stacks
admits a Leray spectral sequence with second page `H^p(Y, R^q f_{QCoh,*} F)`,
converging to `H^{p + q}(X, F)`. -/

