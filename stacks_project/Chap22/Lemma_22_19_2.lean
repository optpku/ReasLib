/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.PontryaginDual.TensorHom
import StacksCheckRecall

@[expose] public section

open CategoryTheory DifferentialGradedModule

universe v

variable {A : CochainDGAlgebra.{0, v} ℤ}

/- Lemma 22.19.2 (1) (09K3): morphisms `N ⟶ Mᵛ` are canonically cochain maps
`N ⊗_A M ⟶ ℚ/ℤ[0]`. -/

/- Lemma 22.19.2 (2) (09K3): cochain maps `N ⊗_A M ⟶ ℚ/ℤ[0]` are canonically
differential graded `A`-balanced pairings `N × M ⟶ ℚ/ℤ`. -/

