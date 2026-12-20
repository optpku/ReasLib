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
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Induced.Preadditive
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Associated Graded on Finite Filtered Derived Categories

The concrete descent construction takes its inversion certificate as explicit input.  The source
theorem establishing that certificate is a separate Prop-valued proof obligation, so no derived
functor data is built from a deferred proof.  Bounded variants are kept in a separate module
because they additionally depend on the standard t-structure.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory.FilteredObject.FiniteDerived

variable (C : Type u) [Category.{v} C] [Abelian C]
variable [HasDerivedCategory (GradedObject ℤ C)]

namespace AssociatedGraded

/-- The finite associated-graded homotopy functor followed by ordinary derived localization. -/
@[stacks 05S3 "finite filtered associated graded derived functor"]
noncomputable def homotopy :
    HomotopyCategory (FilteredObject.Finite C ℤᵒᵖ) (ComplexShape.up ℤ) ⥤
      DerivedCategory (GradedObject ℤ C) :=
  Functor.Homotopy.toDerived (FilteredObject.Finite.AssociatedGraded.functor C)

/-- The finite associated-graded homotopy-to-derived functor commutes with integer shifts. -/
@[stacks 05S3 "finite filtered associated graded derived functor"]
noncomputable instance Homotopy.commShift :
    (homotopy C).CommShift ℤ :=
  inferInstanceAs
    ((Finite.AssociatedGraded.homotopy C ⋙ DerivedCategory.Qh).CommShift ℤ)

end AssociatedGraded

namespace GradedPiece

variable [HasDerivedCategory C]

/-- The `p`-th finite associated-graded piece, followed by ordinary derived localization. -/
@[stacks 05S3 "finite filtered derived graded piece"]
noncomputable def homotopy (p : ℤ) :
    HomotopyCategory (FilteredObject.Finite C ℤᵒᵖ) (ComplexShape.up ℤ) ⥤ DerivedCategory C :=
  Functor.Homotopy.Comp.toDerived
    (FilteredObject.Finite.AssociatedGraded.functor C) (GradedObject.eval p)

/-- Derived evaluation of the associated-graded homotopy functor agrees with the direct
homotopy-level `p`-th graded-piece functor. -/
@[stacks 05S3 "finite filtered derived graded piece"]
noncomputable def compIso (p : ℤ) :
    AssociatedGraded.homotopy C ⋙ (GradedObject.eval p).mapDerivedCategory ≅ homotopy C p :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (GradedObject.eval p).mapDerivedCategoryFactorsh ≪≫
      (Functor.associator _ _ _).symm

end GradedPiece

end CategoryTheory.FilteredObject.FiniteDerived
