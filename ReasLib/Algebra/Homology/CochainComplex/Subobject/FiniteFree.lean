/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Subobject.Basic
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import ReasLib.Algebra.Homology.HomologicalComplex.Termwise
import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite-free subcomplexes

This leaf owns the existence of a bounded finite-free subcomplex containing a prescribed finite
family of homogeneous elements.

@stack 0FNR
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace CochainComplex

variable {R : Type u} [Ring R]
variable {ι : Type*} [Finite ι]

-- Proof strategy: choose the upper support bound from `hbounded`, then recurse down through the
-- finitely many relevant degrees.  In each free term, enlarge the finite set of prescribed
-- elements and incoming differential images to a finite free direct summand, and package the
-- compatible inclusions as a bounded `Subobject F` with the required lifts.

end CochainComplex
