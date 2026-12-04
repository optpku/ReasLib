/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.TwoFibreProduct.Basic
public import ReasLib.CategoryTheory.Fibered.Stack.TwoFibreProduct.Discrete
public import ReasLib.CategoryTheory.Fibered.Stack.TwoFibreProduct.Pseudofunctor
public import ReasLib.CategoryTheory.Fibered.Stack.TwoFibreProduct.Thin
public import ReasLib.CategoryTheory.Fibered.Stack.PseudoPullback.Faithful
public import ReasLib.CategoryTheory.Fibered.Stack.PseudoPullback.Equivalence

/-!
# Two-fibre products of stacks in groupoids

This module collects the canonical two-fibre product of stacks in groupoids, its
pseudopullback universal property, and its pseudofunctoriality on cospans. It re-exports
closure results for discrete and thin fibres, as well as results on faithfulness and
equivalences in bilimit pseudopullbacks.
-/
