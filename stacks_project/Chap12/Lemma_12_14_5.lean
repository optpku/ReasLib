/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Homology.DegreewiseSplit.ChainHomology
import StacksCheckRecall

@[expose] public section

open CategoryTheory ComplexShape HomologicalComplex

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {S : ShortComplex (ChainComplex C ℤ)}
variable (hS : S.ShortExact)
variable (σ : ∀ n : ℤ, (S.degreewise n).Splitting) (i : ℤ)

/- Lemma 12.14.5: the shifted homology map induced by the degreewise-split chain connecting
morphism is the boundary in the long exact homology sequence. -/

