/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.Algebra.Module.PureSpreadout.AtPrime

@[expose] public section

universe u v w

open scoped TensorProduct TensorProduct.Right

/- Lemma 38.25.8: in the setup of 38.25.6.1, after localizing at any prime
`p` there is a finitely generated ideal `I ≤ p Aₚ` such that, modulo `I`,
`N` has a pure spreadout on a principal open containing its localization locus. -/

