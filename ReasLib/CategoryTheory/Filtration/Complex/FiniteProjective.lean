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

public import ReasLib.Algebra.Homology.CochainComplex.FiniteProjective
public import ReasLib.CategoryTheory.Filtration.Complex.FiniteForget
public import ReasLib.CategoryTheory.Filtration.FiniteProjective

/-!
# Bounded filtered finite-projective complexes

Bounded cochain complexes whose terms are finite filtered finite-projective modules
have bounded finite-projective underlying and associated-graded complexes.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open ComplexShape
open scoped ZeroObject

universe u

namespace CochainComplex

variable {Λ : Type u} [Ring Λ]

/-- A cochain complex of finite filtered left `Λ`-modules is bounded filtered finite
projective when it is bounded on both sides and each term is a filtered finite
projective object of `FilteredObject.Finite (ModuleCat Λ) ℤᵒᵖ`. -/
class IsBoundedFilteredFiniteProjective
    (P : CochainComplex (FilteredObject.Finite (ModuleCat.{u} Λ) ℤᵒᵖ) ℤ) : Prop where
  /-- The complex is bounded on both sides. -/
  bounded : ∃ a b : ℤ, P.IsStrictlyGE a ∧ P.IsStrictlyLE b
  /-- Each term is a filtered finite projective object. -/
  filteredFiniteProjective (n : ℤ) :
    FilteredObject.IsFilteredFiniteProjective (P.X n).obj

end CochainComplex

namespace CategoryTheory.FilteredObject.Finite.GradedPiece

variable {Λ : Type u} [Ring Λ]

/-- Termwise `p`-th associated graded of a cochain complex of finite filtered modules. -/
noncomputable abbrev cochain (p : ℤ) :
    CochainComplex (FilteredObject.Finite (ModuleCat.{u} Λ) ℤᵒᵖ) ℤ ⥤ CochainComplex (ModuleCat.{u} Λ) ℤ :=
  AssociatedGraded.cochain (ModuleCat.{u} Λ) ⋙
    (GradedObject.eval p).mapHomologicalComplex (up ℤ)

end CategoryTheory.FilteredObject.Finite.GradedPiece

namespace CochainComplex

variable {Λ : Type u} [Ring Λ]

end CochainComplex
