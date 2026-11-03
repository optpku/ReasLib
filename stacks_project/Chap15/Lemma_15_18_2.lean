/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Flat.Locus.Descent
import StacksCheckRecall

/-!
# Descent of the closed-fiber flatness condition

Lemma 15.18.2 is the closed-subset descent theorem for a tensor-product base change.

@stack 05LL
-/

@[stacks 05LL "fiber of a tensor-product base change"]
#check @Algebra.TensorProduct.fiberRightAlgEquiv
