/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Homology.Augment
public import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-!
# Sequential colimits and cochain truncation

For cochain complexes of modules over a commutative ring indexed by the natural numbers,
truncation drops degree zero and reindexes the remaining terms. Evaluating a truncated
complex in degree `p` is naturally isomorphic to evaluating the original complex in degree
`p + 1`. Since colimits of cochain complexes are computed degreewise, this identification
shows that truncation preserves sequential colimits.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits ComplexShape

universe u

namespace CochainComplex.truncate

variable {A : Type u} [CommRing A]

/-- Evaluation after cochain truncation is naturally isomorphic to evaluation one degree
higher. -/
noncomputable def compEvalIso (p : ℕ) :
    CochainComplex.truncate ⋙
        HomologicalComplex.eval (ModuleCat A) (up ℕ) p ≅
      HomologicalComplex.eval (ModuleCat A) (up ℕ) (p + 1) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _)

/-- Cochain truncation preserves sequential colimits. -/
noncomputable instance preservesSequentialColimits :
    PreservesColimitsOfShape ℕ
      (CochainComplex.truncate :
        CochainComplex (ModuleCat A) ℕ ⥤ CochainComplex (ModuleCat A) ℕ) :=
  HomologicalComplex.preservesColimitsOfShape_of_eval _ (fun p ↦
    preservesColimitsOfShape_of_natIso (compEvalIso p).symm)

end CochainComplex.truncate

end
