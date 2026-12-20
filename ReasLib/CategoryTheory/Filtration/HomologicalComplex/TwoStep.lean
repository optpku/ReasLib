/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
-/

module

public import ReasLib.CategoryTheory.Filtration.HomologicalComplex.Functors
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequence

/-!
# Two-Step Quotients of Filtered Homological Complexes

For a homological complex in filtered objects, this file constructs the canonical short exact
sequence

`0 ⟶ gradedPiece K (p + 1) ⟶ quotient K p ⟶ gradedPiece K p ⟶ 0`

and its connecting morphism in homology.  The construction is independent of the complex shape.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u w

namespace CategoryTheory
namespace HomologicalComplex.Filtered
namespace TwoStep

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {ι : Type w} {c : ComplexShape ι}

namespace GradedPiece

/-- The categorical cokernel presentation of the `p`-th graded-piece complex. -/
noncomputable abbrev cokernel
    (K : HomologicalComplex (FilteredObject C ℤᵒᵖ) c) (p : ℤ) :
    HomologicalComplex C c :=
  Limits.cokernel (Stage.comparison K (lt_add_one p).le)

end GradedPiece

end TwoStep
end HomologicalComplex.Filtered
end CategoryTheory
