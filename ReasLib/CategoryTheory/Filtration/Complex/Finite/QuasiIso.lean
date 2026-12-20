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

public import ReasLib.CategoryTheory.Filtration.Complex.Finite.Bounded
public import ReasLib.CategoryTheory.Filtration.HomologicalComplex.QuasiIso
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Quasi-isomorphisms of finite filtered complexes

For complexes with termwise finite filtrations in an abelian category, the associated-graded
criterion agrees with the degreewise criterion. This also applies to bounded-below complexes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.HomologicalComplex.Filtered

universe v u

namespace CategoryTheory.FilteredObject.Finite.CochainComplex

variable {C : Type*} [Category* C] [Abelian C]

/-- The finite associated-graded criterion agrees with the criterion for all filtered
complexes after forgetting the finiteness witnesses. -/
lemma quasiIso_iff_isFilteredQuasiIso {K L : Finite.CochainComplex C} (f : K ⟶ L) :
    quasiIso C f ↔ IsFilteredQuasiIso ((inclusion C).map f) := by
  rw [isFilteredQuasiIso_iff_quasiIso_associatedGradedMap]
  rfl

end CategoryTheory.FilteredObject.Finite.CochainComplex

namespace CategoryTheory.FilteredObject.Finite.Plus

section Basic

variable (C : Type u) [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [HasCokernels C] [CategoryWithHomology (GradedObject ℤ C)]

/-- The morphism property of bounded-below finite filtered cochain maps whose associated-graded
maps are quasi-isomorphisms. -/
@[stacks 05RZ "bounded-below finite filtered cochain quasi-isomorphism"]
abbrev QuasiIso :
    MorphismProperty (CochainComplex.Plus (FilteredObject.Finite C ℤᵒᵖ)) :=
  (Finite.CochainComplex.quasiIso C).inverseImage
    (CochainComplex.Plus.ι (FilteredObject.Finite C ℤᵒᵖ))

end Basic

variable {C : Type*} [Category* C] [Abelian C]
  {K L : CochainComplex.Plus (FilteredObject.Finite C ℤᵒᵖ)}

/-- For bounded-below finite filtered complexes one may test the graded pieces separately. -/
theorem quasiIso_iff (f : K ⟶ L) :
    QuasiIso C f ↔ ∀ p : ℤ, _root_.QuasiIso (((GradedPiece.cochain C p).map f).hom) := by
  change Finite.CochainComplex.quasiIso C f.hom ↔ _
  rw [Finite.CochainComplex.quasiIso_iff_isFilteredQuasiIso, isFilteredQuasiIso_iff]
  rfl

end CategoryTheory.FilteredObject.Finite.Plus
