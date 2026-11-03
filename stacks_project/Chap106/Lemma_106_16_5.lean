/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.DirectImage.Kunneth
import StacksCheckRecall

/-! Easy Künneth formula for quasi-coherent structure sheaves. -/

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.AlgebraicStack AlgebraicGeometry.GroupoidsOver
open scoped Bicategory
noncomputable section
universe u

/- Lemma 106.16.5: the canonical Künneth morphism is an isomorphism. -/

