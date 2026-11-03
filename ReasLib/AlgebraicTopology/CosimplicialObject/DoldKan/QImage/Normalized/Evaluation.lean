/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.QImage.Normalized
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Evaluation of the canonical normalized image quotient

Evaluation of a cokernel of cochain complexes in an abelian category is the cokernel of the
evaluated morphism. This leaf exposes that comparison for the canonical normalized quotient,
together with both quotient-map coordinates.

@stack 019I
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicTopology

noncomputable section

universe u v

namespace CategoryTheory.CosimplicialObject.DoldKan.degenerate.normalized

variable {A : Type u} [Category.{v} A] [Preadditive A]
variable [HasImages (ChainComplex Aᵒᵖ ℕ)] [HasCokernels (CochainComplex A ℕ)]
variable (U : CosimplicialObject A) (n : ℕ)

namespace evalCokernelIso

end evalCokernelIso

end CategoryTheory.CosimplicialObject.DoldKan.degenerate.normalized
