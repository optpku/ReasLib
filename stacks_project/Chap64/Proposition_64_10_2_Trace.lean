/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.FiniteProjective.Trace
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect.Trace

/-!
# Alternating traces of perfect complexes

The shared alternating cochain trace and the derived trace of a perfect
endomorphism both take values in `R♮`.
-/

universe u

open CategoryTheory HomologicalComplex
open scoped Ring

#check (CochainComplex.IsBoundedFiniteProjective.traceNatural :
    ∀ {R : Type u} [Ring R] {P : CochainComplex (ModuleCat R) ℤ}
    [P.IsBoundedFiniteProjective], (P ⟶ P) →+ R♮)

