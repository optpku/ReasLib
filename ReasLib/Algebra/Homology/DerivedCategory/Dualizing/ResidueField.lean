/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.FiniteCoextension
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Uniqueness
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian

/-!
# Dualizing complexes and residue fields

This module re-exports finite coextension and the duality and invertible-object
setup used in uniqueness questions for dualizing complexes. The ideal quotient
API supplies Noetherianity for quotients such as the residue field obtained
by dividing a Noetherian local ring by its maximal ideal.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.IsDualizingComplex

end CategoryTheory.DerivedCategory.IsDualizingComplex
