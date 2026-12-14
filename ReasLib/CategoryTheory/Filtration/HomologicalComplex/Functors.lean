/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.Additive
public import ReasLib.CategoryTheory.Filtration.Functors

/-!
# Functors on Filtered Homological Complexes

This module owns the shape-independent functors on a homological complex in filtered objects:
forgetting the filtration, evaluating a filtration stage, and passing to associated graded pieces.
The homology-specific API is kept in `HomologicalComplex/Homology`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u w

namespace CategoryTheory
namespace HomologicalComplex.Filtered

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
variable {ι : Type w} {c : ComplexShape ι}

/-- The functor forgetting the filtration on a homological complex in filtered objects. -/
@[stacks 012C "underlying functor of a filtered homological complex"]
abbrev underlyingFunctor :
    HomologicalComplex (DecreasingFilteredObject C) c ⥤ HomologicalComplex C c :=
  DecreasingFilteredObject.forget.mapHomologicalComplex c

/-- Forget the filtration on a homological complex in filtered objects. -/
abbrev underlying (K : HomologicalComplex (DecreasingFilteredObject C) c) : HomologicalComplex C c :=
  underlyingFunctor.obj K

/-- The morphism on underlying homological complexes induced by a filtered-complex morphism. -/
@[stacks 012C "underlying map of a filtered homological complex"]
abbrev underlyingMap {K L : HomologicalComplex (DecreasingFilteredObject C) c} (f : K ⟶ L) :
    underlying K ⟶ underlying L :=
  underlyingFunctor.map f

namespace Stage

/-- Evaluation at filtration stage `p`, applied degreewise to filtered homological complexes. -/
@[stacks 012C "filtration-stage functor on filtered homological complexes"]
abbrev functor (p : ℤ) :
    HomologicalComplex (DecreasingFilteredObject C) c ⥤ HomologicalComplex C c :=
  (DecreasingFilteredObject.Stage.functor p).mapHomologicalComplex c

/-- Evaluate a homological complex in filtered objects at filtration stage `p`. -/
@[stacks 012C "filtered stage complex"]
abbrev complex (K : HomologicalComplex (DecreasingFilteredObject C) c) (p : ℤ) :
    HomologicalComplex C c :=
  (functor p).obj K

/-- The morphism on `p`-th stage complexes induced by a filtered-complex morphism. -/
@[stacks 012C "map of filtered stage complexes"]
abbrev map {K L : HomologicalComplex (DecreasingFilteredObject C) c} (f : K ⟶ L) (p : ℤ) :
    complex K p ⟶ complex L p :=
  (functor p).map f

/-- The canonical map from filtration stage `q` to filtration stage `p` when `p ≤ q`. -/
@[stacks 012C "stage comparison"]
abbrev comparison (K : HomologicalComplex (DecreasingFilteredObject C) c) {p q : ℤ}
    (hpq : p ≤ q) : complex K q ⟶ complex K p :=
  (NatTrans.mapHomologicalComplex (DecreasingFilteredObject.Stage.mapOfLE hpq) c).app K

/-- The canonical inclusion of a filtration-stage complex into the underlying complex. -/
@[stacks 012C "stage inclusion"]
abbrev inclusion (K : HomologicalComplex (DecreasingFilteredObject C) c) (p : ℤ) :
    complex K p ⟶ underlying K :=
  (NatTrans.mapHomologicalComplex (DecreasingFilteredObject.Stage.toForget p) c).app K

namespace Inclusion

end Inclusion

namespace Comparison

end Comparison

end Stage

section Graded

variable [HasCokernels C]

/-- Apply the associated-graded functor degreewise to filtered homological complexes. -/
@[stacks 012C "associated-graded functor on filtered homological complexes"]
noncomputable abbrev associatedGradedFunctor :
    HomologicalComplex (DecreasingFilteredObject C) c ⥤
      HomologicalComplex (GradedObject ℤ C) c :=
  DecreasingFilteredObject.associatedGradedFunctor.mapHomologicalComplex c

/-- Apply the associated-graded functor degreewise to a filtered homological complex. -/
noncomputable abbrev associatedGraded
    (K : HomologicalComplex (DecreasingFilteredObject C) c) :
    HomologicalComplex (GradedObject ℤ C) c :=
  associatedGradedFunctor.obj K

/-- The map on associated-graded homological complexes induced by a filtered-complex morphism. -/
@[stacks 012C "map of associated-graded homological complexes"]
noncomputable abbrev associatedGradedMap {K L : HomologicalComplex (DecreasingFilteredObject C) c}
    (f : K ⟶ L) : associatedGraded K ⟶ associatedGraded L :=
  associatedGradedFunctor.map f

/-- Evaluation of the associated graded object in degree `p`, applied degreewise to filtered
homological complexes. -/
@[stacks 012C "graded-piece functor on filtered homological complexes"]
noncomputable abbrev gradedPieceFunctor (p : ℤ) :
    HomologicalComplex (DecreasingFilteredObject C) c ⥤ HomologicalComplex C c :=
  (DecreasingFilteredObject.associatedGradedFunctor ⋙ GradedObject.eval p).mapHomologicalComplex c

/-- The `p`-th graded-piece homological complex of a filtered homological complex. -/
@[stacks 012C "graded piece of a filtered homological complex"]
noncomputable abbrev gradedPiece
    (K : HomologicalComplex (DecreasingFilteredObject C) c) (p : ℤ) :
    HomologicalComplex C c :=
  (gradedPieceFunctor p).obj K

/-- The map on `p`-th graded-piece complexes induced by a filtered-complex morphism. -/
@[stacks 012C "map of graded-piece homological complexes"]
noncomputable abbrev gradedPieceMap {K L : HomologicalComplex (DecreasingFilteredObject C) c}
    (f : K ⟶ L) (p : ℤ) : gradedPiece K p ⟶ gradedPiece L p :=
  (gradedPieceFunctor p).map f

end Graded

end HomologicalComplex.Filtered
end CategoryTheory
