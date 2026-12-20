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

public import ReasLib.CategoryTheory.Filtration.Complex.FiniteForget
public import ReasLib.CategoryTheory.Filtration.Biproduct
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.Algebra.Homology.HomotopyCategory.Triangulated
public import ReasLib.CategoryTheory.GradedObject.Homology
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Homological functors attached to finite filtered complexes

This leaf owns the standard homology functors obtained after associated graded, evaluation at a
grading degree, and forgetting the filtration.  It is independent of derived categories and
provides degree-zero specializations together with the shift-sequence instances expected by
homological downstream APIs.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ComplexShape

noncomputable section

universe v u

namespace CategoryTheory.FilteredObject

variable (C : Type u) [Category.{v} C] [Abelian C]

namespace Finite

namespace GradedPiece

/-- Degree-`n` homology after the `p`-th associated-graded piece. -/
@[stacks 05S0 "finite filtered graded-piece homology"]
noncomputable def homology (p n : ℤ) :
    HomotopyCategory (FilteredObject.Finite C ℤᵒᵖ) (up ℤ) ⥤ C :=
  Finite.AssociatedGraded.homotopy C ⋙
    (GradedObject.eval p).mapHomotopyCategory (up ℤ) ⋙
    HomotopyCategory.homologyFunctor C (up ℤ) n

namespace Homology

/-- Degree-zero homology after the `p`-th associated-graded piece. -/
@[stacks 05S0 "finite filtered graded-piece degree-zero homology"]
noncomputable abbrev zero (p : ℤ) :=
  homology C p 0

namespace Zero

/-- The canonical shift sequence whose degree-`n` term is homology in degree `n` of the
`p`-th associated-graded piece. -/
@[stacks 05S0 "finite filtered graded-piece degree-zero homology"]
noncomputable instance shiftSequence (p : ℤ) :
    (zero C p).ShiftSequence ℤ :=
  inferInstanceAs
    ((Finite.AssociatedGraded.homotopy C ⋙
      (GradedObject.eval p).mapHomotopyCategory (up ℤ) ⋙
      HomotopyCategory.homologyFunctor C (up ℤ) 0).ShiftSequence ℤ)

end Zero

end Homology

end GradedPiece

namespace Forget

/-- Degree-`n` homology after forgetting a finite filtration. -/
@[stacks 05S0 "finite filtered forgetful homology"]
noncomputable def homology (n : ℤ) :
    HomotopyCategory (FilteredObject.Finite C ℤᵒᵖ) (up ℤ) ⥤ C :=
  Finite.Forget.homotopy C ⋙ HomotopyCategory.homologyFunctor C (up ℤ) n

namespace Homology

/-- Degree-zero homology after forgetting a finite filtration. -/
@[stacks 05S0 "finite filtered forgetful degree-zero homology"]
noncomputable abbrev zero :=
  homology C 0

namespace Zero

/-- The canonical shift sequence whose degree-`n` term is homology in degree `n` after
forgetting the finite filtration. -/
@[stacks 05S0 "finite filtered forgetful degree-zero homology"]
noncomputable instance shiftSequence :
    (zero C).ShiftSequence ℤ :=
  inferInstanceAs
    ((Finite.Forget.homotopy C ⋙
      HomotopyCategory.homologyFunctor C (up ℤ) 0).ShiftSequence ℤ)

end Zero

end Homology

end Forget

end Finite

end CategoryTheory.FilteredObject
