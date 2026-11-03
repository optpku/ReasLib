/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Sequential.Tensor
import StacksCheckRecall

/-!
@stack 091H

Lemma 15.88.9 is the canonical derived tensor product on modules over a sequential varying-ring
system.  Its construction uses stagewise K-flat representatives; the shared `DerivedTensor` API
owns the tensor, symmetry, and triangulated exactness.
-/

@[expose] public section

open CategoryTheory ComplexShape

/- Lemma 15.88.9 (1): the unbounded derived tensor product exists. -/

/- Lemma 15.88.9 (2): evaluation at every stage is compatible with derived tensor product. -/

/- Lemma 15.88.9 (3): the derived tensor product is symmetric. -/

/- Lemma 15.88.9 (4): fixing either tensor factor gives a triangulated functor. -/

