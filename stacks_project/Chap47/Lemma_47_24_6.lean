/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.UpperShriek.BaseChange.Perfect

@[expose] public section

open CategoryTheory
open ModuleCat
open UpperShriek
open Presentation
open scoped TensorProduct

noncomputable section

universe u

/- Lemma 47.24.6: if `R` and `R'` are Noetherian and `R → A` is flat and of finite type,
the upper-shriek base-change comparison is invertible as a natural transformation. -/

