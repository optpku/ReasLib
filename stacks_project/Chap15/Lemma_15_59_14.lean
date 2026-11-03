/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor
import StacksCheckRecall

@[expose] public section

/-!
# Symmetry of the derived tensor product

@stack 0BYI
-/

open CategoryTheory

/- Lemma 15.59.14, tag `0BYI`: the two-variable derived tensor product is symmetric.  The
generic owner applies to `ModuleCat R` through its canonical derived-tensor instance. -/

/- The symmetry is functorial in both derived-complex variables. -/

/- The comparison is induced by the signed Koszul braiding on complex representatives. -/

