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
public import ReasLib.CategoryTheory.GradedObject.QuasiIso
public import ReasLib.CategoryTheory.MorphismProperty.Infimum

/-!
# Filtered quasi-isomorphisms

A map is a filtered quasi-isomorphism if it is a quasi-isomorphism on each graded piece.
Over an abelian category this is equivalent to being a quasi-isomorphism on the associated
graded complex. Both criteria apply to complexes of any shape.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.HomologicalComplex.Filtered

variable {C : Type*} [Category* C] {ι : Type*} {c : ComplexShape ι}

section

variable [HasZeroMorphisms C] [HasCokernels C] [CategoryWithHomology C]
  {K L M : HomologicalComplex (FilteredObject C ℤᵒᵖ) c}

/-- A map of filtered complexes is a filtered quasi-isomorphism if it induces a
quasi-isomorphism on every graded piece. -/
class IsFilteredQuasiIso (f : K ⟶ L) : Prop where
  /-- The map induced on the graded piece of index `p` is a quasi-isomorphism. -/
  gradedPiece (p : ℤ) : QuasiIso (gradedPieceMap f p)

attribute [instance] IsFilteredQuasiIso.gradedPiece

theorem isFilteredQuasiIso_iff (f : K ⟶ L) :
    IsFilteredQuasiIso f ↔ ∀ p : ℤ, QuasiIso ((gradedPieceFunctor p).map f) :=
  ⟨fun h => h.gradedPiece, fun h => ⟨h⟩⟩

variable (C c)

/-- The class of filtered quasi-isomorphisms, viewed as a morphism property. -/
def quasiIso : MorphismProperty (HomologicalComplex (FilteredObject C ℤᵒᵖ) c) :=
  ⨅ p : ℤ, (_root_.HomologicalComplex.quasiIso C c).inverseImage (gradedPieceFunctor p)

variable {C c}

@[simp]
lemma mem_quasiIso_iff (f : K ⟶ L) : quasiIso C c f ↔ IsFilteredQuasiIso f := by
  simp only [quasiIso, MorphismProperty.iInf_iff, MorphismProperty.inverseImage_iff,
    _root_.HomologicalComplex.mem_quasiIso_iff, isFilteredQuasiIso_iff]

instance : (quasiIso C c).IsMultiplicative := by
  unfold quasiIso
  infer_instance
instance : (quasiIso C c).HasTwoOutOfThreeProperty := by
  unfold quasiIso
  infer_instance
instance : (quasiIso C c).IsStableUnderRetracts := by
  unfold quasiIso
  infer_instance
instance : (quasiIso C c).RespectsIso := by
  unfold quasiIso
  infer_instance

instance (f : K ⟶ L) [IsIso f] : IsFilteredQuasiIso f :=
  (isFilteredQuasiIso_iff f).2 fun _ => inferInstance

instance (f : K ⟶ L) (g : L ⟶ M)
    [hf : IsFilteredQuasiIso f] [hg : IsFilteredQuasiIso g] : IsFilteredQuasiIso (f ≫ g) :=
  (mem_quasiIso_iff _).1 ((quasiIso C c).comp_mem _ _
    ((mem_quasiIso_iff _).2 hf) ((mem_quasiIso_iff _).2 hg))

end

/-- In an abelian category the single map on the associated graded complex detects
filtered quasi-isomorphisms. -/
theorem isFilteredQuasiIso_iff_quasiIso_associatedGradedMap [Abelian C]
    {K L : HomologicalComplex (FilteredObject C ℤᵒᵖ) c} (f : K ⟶ L) :
    IsFilteredQuasiIso f ↔ QuasiIso (associatedGradedMap f) := by
  rw [isFilteredQuasiIso_iff, GradedObject.quasiIso_iff_componentwise]
  rfl

end CategoryTheory.HomologicalComplex.Filtered
