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

public import ReasLib.CategoryTheory.Filtration.Complex.Finite
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Tactic.CrossRefAttribute

/-!
# Forgetful functors for finite filtered complexes

This leaf contains the cochain-level and homotopy-level forgetful functors for finite filtered
complexes.  It deliberately stops before derived localization, so computations involving the
underlying complex do not require a chosen derived category.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ComplexShape

noncomputable section

universe v u

namespace CategoryTheory.FilteredObject

variable (C : Type u) [Category.{v} C] [Abelian C]

namespace Finite.Forget

/-- Forget the finite filtration termwise on cochain complexes. -/
@[stacks 05RZ "finite filtered cochain forgetful functor"]
noncomputable abbrev cochain :
    CochainComplex (FilteredObject.Finite C ℤᵒᵖ) ℤ ⥤ CochainComplex C ℤ :=
  (FilteredObject.Finite.forget C ℤᵒᵖ).mapHomologicalComplex (up ℤ)

/-- Forget the finite filtration after passing to the homotopy category. -/
@[stacks 05RZ "finite filtered homotopy forgetful functor"]
noncomputable def homotopy :
    HomotopyCategory (FilteredObject.Finite C ℤᵒᵖ) (up ℤ) ⥤
      HomotopyCategory C (up ℤ) :=
  (FilteredObject.Finite.forget C ℤᵒᵖ).mapHomotopyCategory (up ℤ)

namespace Homotopy

/-- The finite filtered forgetful homotopy functor carries the canonical shift comparison. -/
@[stacks 05RZ "finite filtered homotopy forgetful functor"]
noncomputable instance commShift :
    (homotopy C).CommShift ℤ :=
  inferInstanceAs (((FilteredObject.Finite.forget C ℤᵒᵖ).mapHomotopyCategory (up ℤ)).CommShift ℤ)

/-- The homotopy forgetful functor factors the cochain forgetful functor through the canonical
homotopy quotients. -/
@[stacks 05RZ "finite filtered homotopy forgetful functor"]
noncomputable def factors :
    HomotopyCategory.quotient (FilteredObject.Finite C ℤᵒᵖ) (up ℤ) ⋙
        homotopy C ≅
      cochain C ⋙ HomotopyCategory.quotient C (up ℤ) :=
  (FilteredObject.Finite.forget C ℤᵒᵖ).mapHomotopyCategoryFactors (up ℤ)

end Homotopy

end Finite.Forget

end CategoryTheory.FilteredObject
