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

public import ReasLib.CategoryTheory.Filtration.Derived.Quotient
public import ReasLib.CategoryTheory.Filtration.Complex.FiniteForget
public import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Induced.Preadditive
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Forgetting finite filtrations after derived localization

The homotopy-level functor is induced directly by forgetting the filtration.  Its descent still
uses the finite filtered localization, whose weak equivalences are detected by associated graded.
This leaf keeps that (Prop-valued) inversion certificate explicit so no non-Prop derived data
depends on a deferred proof.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MorphismProperty
open ComplexShape

noncomputable section

universe v u

namespace CategoryTheory.FilteredObject.FiniteDerived

variable (C : Type u) [Category.{v} C] [Abelian C] [HasDerivedCategory C]

namespace Forget

/-- The forgetful functor from finite filtered homotopy complexes to the ordinary derived
category. -/
@[stacks 05S3 "finite filtered forgetful derived functor"]
noncomputable def homotopy :
    HomotopyCategory (FilteredObject.Finite C ℤᵒᵖ) (up ℤ) ⥤ DerivedCategory C :=
  Functor.Homotopy.toDerived (FilteredObject.Finite.forget C ℤᵒᵖ)

/-- The finite filtered forgetful homotopy-to-derived functor commutes with integer shifts. -/
@[stacks 05S3 "finite filtered forgetful derived functor"]
noncomputable instance Homotopy.commShift :
    (homotopy C).CommShift ℤ :=
  inferInstanceAs
    ((Finite.Forget.homotopy C ⋙ DerivedCategory.Qh).CommShift ℤ)

end Forget

end CategoryTheory.FilteredObject.FiniteDerived
