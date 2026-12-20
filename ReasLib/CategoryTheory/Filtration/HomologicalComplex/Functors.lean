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

public import Mathlib.Algebra.Homology.Additive
public import ReasLib.CategoryTheory.Filtration.Functors

/-!
# Functors on Filtered Homological Complexes

For any shape, evaluate the filtration of each term, forget it, or take the associated
graded object. Comparisons between stages and their inclusions into the underlying complex
are natural in the filtered complex. Specializing the shape to `ComplexShape.up ℤ` gives
the corresponding operations on filtered cochain complexes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe v u w

namespace CategoryTheory
namespace HomologicalComplex.Filtered

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
variable {ι : Type w} {c : ComplexShape ι}

/-- The functor forgetting the filtration on a homological complex in filtered objects. -/
@[stacks 012C "underlying functor of a filtered homological complex"]
abbrev underlyingFunctor :
    HomologicalComplex (FilteredObject C ℤᵒᵖ) c ⥤ HomologicalComplex C c :=
  FilteredObject.forget.mapHomologicalComplex c

/-- Forget the filtration on a homological complex in filtered objects. -/
abbrev underlying (K : HomologicalComplex (FilteredObject C ℤᵒᵖ) c) : HomologicalComplex C c :=
  underlyingFunctor.obj K

/-- The morphism on underlying homological complexes induced by a filtered-complex morphism. -/
@[stacks 012C "underlying map of a filtered homological complex"]
abbrev underlyingMap {K L : HomologicalComplex (FilteredObject C ℤᵒᵖ) c} (f : K ⟶ L) :
    underlying K ⟶ underlying L :=
  underlyingFunctor.map f

/-- Forgetting a filtration preserves identity morphisms. -/
@[simp, stacks 012C "identity on the underlying complex"]
theorem underlyingMap_id (K : HomologicalComplex (FilteredObject C ℤᵒᵖ) c) :
    underlyingMap (𝟙 K) = 𝟙 (underlying K) :=
  underlyingFunctor.map_id K

/-- Forgetting a filtration preserves composites. -/
@[simp, stacks 012C "composition of maps on underlying complexes"]
theorem underlyingMap_comp {K L M : HomologicalComplex (FilteredObject C ℤᵒᵖ) c}
    (f : K ⟶ L) (g : L ⟶ M) :
    underlyingMap (f ≫ g) = underlyingMap f ≫ underlyingMap g :=
  underlyingFunctor.map_comp f g

namespace Stage

/-- Evaluation at filtration stage `p`, applied degreewise to filtered homological complexes. -/
@[stacks 012C "filtration-stage functor on filtered homological complexes"]
abbrev functor (p : ℤ) :
    HomologicalComplex (FilteredObject C ℤᵒᵖ) c ⥤ HomologicalComplex C c :=
  (FilteredObject.eval (op p)).mapHomologicalComplex c

/-- Evaluate a homological complex in filtered objects at filtration stage `p`. -/
@[stacks 012C "filtered stage complex"]
abbrev complex (K : HomologicalComplex (FilteredObject C ℤᵒᵖ) c) (p : ℤ) :
    HomologicalComplex C c :=
  (functor p).obj K

/-- The morphism on `p`-th stage complexes induced by a filtered-complex morphism. -/
@[stacks 012C "map of filtered stage complexes"]
abbrev map {K L : HomologicalComplex (FilteredObject C ℤᵒᵖ) c} (f : K ⟶ L) (p : ℤ) :
    complex K p ⟶ complex L p :=
  (functor p).map f

/-- The natural comparison from the `q`-th stage complex to the `p`-th stage complex for
`p ≤ q`. -/
@[stacks 012C "natural transformation between filtered stages"]
abbrev comparisonNatTrans {p q : ℤ} (hpq : p ≤ q) :
    (functor (C := C) (c := c) q) ⟶ functor p :=
  NatTrans.mapHomologicalComplex (FilteredObject.evalMap (opHomOfLE hpq)) c

/-- The natural inclusion of the `p`-th stage complex into the underlying complex. -/
@[stacks 012C "natural transformation from a filtered stage to the underlying complex"]
abbrev inclusionNatTrans (p : ℤ) :
    (functor (C := C) (c := c) p) ⟶ underlyingFunctor :=
  NatTrans.mapHomologicalComplex (FilteredObject.evalToForget (op p)) c

/-- The canonical map from filtration stage `q` to filtration stage `p` when `p ≤ q`. -/
@[stacks 012C "stage comparison", stacks 012L "filtration-stage comparison"]
abbrev comparison (K : HomologicalComplex (FilteredObject C ℤᵒᵖ) c) {p q : ℤ}
    (hpq : p ≤ q) : complex K q ⟶ complex K p :=
  (comparisonNatTrans hpq).app K

/-- The canonical inclusion of a filtration-stage complex into the underlying complex. -/
@[stacks 012C "stage inclusion"]
abbrev inclusion (K : HomologicalComplex (FilteredObject C ℤᵒᵖ) c) (p : ℤ) :
    complex K p ⟶ underlying K :=
  (inclusionNatTrans p).app K

/-- A component of the stage-comparison natural transformation is the canonical stage
comparison. -/
@[simp, stacks 012C "component of the filtered-stage comparison"]
theorem comparisonNatTrans_app {p q : ℤ} (hpq : p ≤ q)
    (K : HomologicalComplex (FilteredObject C ℤᵒᵖ) c) :
    (comparisonNatTrans (c := c) hpq).app K = comparison K hpq := rfl

/-- A component of the stage-inclusion natural transformation is the canonical inclusion. -/
@[simp, stacks 012C "component of the filtered-stage inclusion"]
theorem inclusionNatTrans_app (p : ℤ)
    (K : HomologicalComplex (FilteredObject C ℤᵒᵖ) c) :
    (inclusionNatTrans (c := c) p).app K = inclusion K p := rfl

/-- Evaluation at a stage preserves identities. -/
@[simp, stacks 012C "identity at a filtration stage"]
theorem map_id (K : HomologicalComplex (FilteredObject C ℤᵒᵖ) c) (p : ℤ) :
    map (𝟙 K) p = 𝟙 (complex K p) :=
  (functor p).map_id K

/-- Evaluation at a stage preserves composites. -/
@[simp, stacks 012C "composition at a filtration stage"]
theorem map_comp {K L M : HomologicalComplex (FilteredObject C ℤᵒᵖ) c}
    (f : K ⟶ L) (g : L ⟶ M) (p : ℤ) :
    map (f ≫ g) p = map f p ≫ map g p :=
  (functor p).map_comp f g

/-- The comparison from a stage to itself is the identity. -/
@[simp, stacks 012L "identity comparison"]
theorem comparison_refl (K : HomologicalComplex (FilteredObject C ℤᵒᵖ) c) (p : ℤ) :
    comparison K (le_refl p) = 𝟙 (complex K p) := by
  apply HomologicalComplex.hom_ext
  intro n
  exact (K.X n).filtration.step_id (op p)

/-- Comparisons compose along the order on the filtration indices. -/
@[stacks 012L "composition of comparisons"]
theorem comparison_comp (K : HomologicalComplex (FilteredObject C ℤᵒᵖ) c) {p q r : ℤ}
    (hpq : p ≤ q) (hqr : q ≤ r) :
    comparison K hqr ≫ comparison K hpq = comparison K (hpq.trans hqr) := by
  apply HomologicalComplex.hom_ext
  intro n
  exact (K.X n).filtration.step_comp (opHomOfLE hqr) (opHomOfLE hpq)

/-- A comparison followed by the inclusion is the inclusion of the later stage. -/
@[reassoc, stacks 012L "stage comparisons commute with inclusions"]
theorem comparison_comp_inclusion (K : HomologicalComplex (FilteredObject C ℤᵒᵖ) c)
    {p q : ℤ} (hpq : p ≤ q) :
    comparison K hpq ≫ inclusion K p = inclusion K q := by
  apply HomologicalComplex.hom_ext
  intro n
  exact (K.X n).filtration.step_comp_ι_app (opHomOfLE hpq)

/-- A filtered morphism commutes with comparison of stages. -/
@[reassoc, stacks 012C "naturality of stage comparisons"]
theorem comparison_naturality {K L : HomologicalComplex (FilteredObject C ℤᵒᵖ) c}
    (f : K ⟶ L) {p q : ℤ} (hpq : p ≤ q) :
    comparison K hpq ≫ map f p = map f q ≫ comparison L hpq :=
  ((comparisonNatTrans hpq).naturality f).symm

/-- A filtered morphism commutes with inclusion of stages. -/
@[reassoc, stacks 012C "naturality of stage inclusions"]
theorem map_comp_inclusion {K L : HomologicalComplex (FilteredObject C ℤᵒᵖ) c}
    (f : K ⟶ L) (p : ℤ) :
    map f p ≫ inclusion L p = inclusion K p ≫ underlyingMap f :=
  (inclusionNatTrans p).naturality f

end Stage

section Graded

variable [HasCokernels C]

/-- Apply the associated-graded functor degreewise to filtered homological complexes. -/
@[stacks 012C "associated-graded functor on filtered homological complexes"]
noncomputable abbrev associatedGradedFunctor :
    HomologicalComplex (FilteredObject C ℤᵒᵖ) c ⥤
      HomologicalComplex (GradedObject ℤ C) c :=
  FilteredObject.grGraded.mapHomologicalComplex c

/-- Apply the associated-graded functor degreewise to a filtered homological complex. -/
noncomputable abbrev associatedGraded
    (K : HomologicalComplex (FilteredObject C ℤᵒᵖ) c) :
    HomologicalComplex (GradedObject ℤ C) c :=
  associatedGradedFunctor.obj K

/-- The map on associated-graded homological complexes induced by a filtered-complex morphism. -/
@[stacks 012C "map of associated-graded homological complexes"]
noncomputable abbrev associatedGradedMap {K L : HomologicalComplex (FilteredObject C ℤᵒᵖ) c}
    (f : K ⟶ L) : associatedGraded K ⟶ associatedGraded L :=
  associatedGradedFunctor.map f

/-- Evaluation of the associated graded object in degree `p`, applied degreewise to filtered
homological complexes. -/
@[stacks 012C "graded-piece functor on filtered homological complexes"]
noncomputable abbrev gradedPieceFunctor (p : ℤ) :
    HomologicalComplex (FilteredObject C ℤᵒᵖ) c ⥤ HomologicalComplex C c :=
  (FilteredObject.gr p).mapHomologicalComplex c

/-- The `p`-th graded-piece homological complex of a filtered homological complex. -/
@[stacks 012C "graded piece of a filtered homological complex"]
noncomputable abbrev gradedPiece
    (K : HomologicalComplex (FilteredObject C ℤᵒᵖ) c) (p : ℤ) :
    HomologicalComplex C c :=
  (gradedPieceFunctor p).obj K

/-- The map on `p`-th graded-piece complexes induced by a filtered-complex morphism. -/
@[stacks 012C "map of graded-piece homological complexes"]
noncomputable abbrev gradedPieceMap {K L : HomologicalComplex (FilteredObject C ℤᵒᵖ) c}
    (f : K ⟶ L) (p : ℤ) : gradedPiece K p ⟶ gradedPiece L p :=
  (gradedPieceFunctor p).map f

end Graded

end HomologicalComplex.Filtered
end CategoryTheory
