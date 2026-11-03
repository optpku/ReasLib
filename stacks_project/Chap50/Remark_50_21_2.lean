/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChernClass.SplittingPrinciple
public import ReasLib.AlgebraicGeometry.ChernClass.Tensor
public import stacks_project.Chap50.Lemma_50_21_1_DeRhamTheory
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open scoped BigOperators

noncomputable section

universe u v

namespace AlgebraicGeometry

open Scheme Scheme.DeRham ChernClass.TotalChernClass

/- Remark 50.21.2 (1): a finite family of finite locally free modules on a qcqs scheme
simultaneously acquires invertible-quotient filtrations after a pullback that is injective on
the graded ring underlying an absolute de Rham Chern theory. -/

/- Remark 50.21.2 (2): the `i`-th absolute de Rham Chern class of `E ⊗ L` is the
binomial sum of the Chern classes of `E` and powers of the first de Rham Chern class of the
invertible module `L`. -/

end AlgebraicGeometry
