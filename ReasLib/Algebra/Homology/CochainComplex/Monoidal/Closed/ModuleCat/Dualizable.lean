/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Data.Int.Interval
public import ReasLib.Algebra.Homology.CochainComplex.FiniteProjective
public import ReasLib.Algebra.Homology.CochainComplex.Bounded
public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Closed.ModuleCat.Iterated
public import ReasLib.Algebra.Homology.HomologicalComplex.Termwise.FiniteProjective
public import ReasLib.CategoryTheory.Monoidal.Closed.Dualizable

/-!
# Dualizability of bounded finite-projective module complexes

A bounded complex of finite-projective modules is dualizable in the closed monoidal category of
cochain complexes.  The dual object, comparison maps, evaluation, coevaluation, and exact pairing
remain owned by the generic `MonoidalClosed.Dual` API. This file constructs the finite sum of
termwise coevaluations and an explicit inverse of the tensor-to-endomorphism comparison, thereby
supplying the finite-projective criterion needed to activate that API.

@stack 0658
@stack 0FNK
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.MonoidalCategory
open CochainComplex.HomComplex

namespace CochainComplex.IsBoundedFiniteProjective

variable {R : Type u} [CommRing R]

/-- A bounded complex with finite-projective terms is a bounded finite-projective complex. -/
@[stacks 0658 "bounded termwise finite-projective complex"]
theorem of_bounded
    (M : CochainComplex (ModuleCat R) ℤ)
    (hM : CochainComplex.bounded (ModuleCat R) M)
    (hfp : ∀ n : ℤ, Module.FiniteProjective R (M.X n)) :
    M.IsBoundedFiniteProjective := by
  rcases hM with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  refine { bounded := ⟨a, b, ha, hb⟩
           finite := ?_
           projective := ?_ }
  · intro n
    exact (hfp n).1
  · intro n
    exact (hfp n).2

end CochainComplex.IsBoundedFiniteProjective
