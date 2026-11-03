/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.Hochschild
import StacksCheckRecall

@[expose] public section

noncomputable section

open CategoryTheory
universe u v

variable {R : Type u} [CommRing R]
variable {A B : CochainDGAlgebra.{u, v} R}

variable (n : ℤ)

/- Remark 22.37.10 (09ST): an additive `R`-linear, shift-compatible equivalence between the derived
categories of `(A, A)`- and `(B, B)`-bimodules which identifies their diagonal objects induces
an `R`-linear equivalence `HHⁿ(A) ≃ₗ[R] HHⁿ(B)`. -/

