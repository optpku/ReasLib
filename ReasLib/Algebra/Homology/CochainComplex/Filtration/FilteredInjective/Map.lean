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

public import ReasLib.Algebra.Homology.CochainComplex.BoundedBelowReplacement.FullSubcategory
public import ReasLib.Algebra.Homology.CochainComplex.Filtration.FilteredInjective.Plus
public import ReasLib.Algebra.Homology.CochainComplex.Bounded.Functor.Naturality.Plus
public import ReasLib.CategoryTheory.Filtration.Complex.Finite.Bounded
public import ReasLib.CategoryTheory.Filtration.FiniteInjective.GradedPiece
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Mapping Bounded-Below Filtered-Injective Complexes

An additive functor preserving monomorphisms commutes with graded pieces on finite
filtered-injectives.  Here that objectwise comparison is lifted to a natural isomorphism of
cochain complexes.  The construction is independent of derived functors and spectral sequences.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CochainComplex.FilteredInjectivePlus.Map

variable {A : Type u₁} {B : Type u₂}
  [Category.{v₁} A] [Category.{v₂} B] [Abelian A] [Abelian B]
  (F : A ⥤ B) [F.Additive] [F.PreservesMonomorphisms]

namespace GradedPiece

omit [F.PreservesMonomorphisms] in
/-- The cochain complex obtained by applying `F` to the canonical injective graded-piece view. -/
@[stacks 05U0 "termwise mapped filtered-injective graded-piece complex"]
noncomputable abbrev termwiseComplex
    (I : CochainComplex.FilteredInjectivePlus A) (p : ℤ) : CochainComplex B ℤ :=
  (F.mapCochainComplexPlus.obj
    ((FilteredObject.Finite.Plus.GradedPiece.cochain A p).obj I.obj)).obj

omit [F.PreservesMonomorphisms] in
/-- The termwise mapped graded-piece map induced by a morphism of bounded-below
filtered-injective complexes. -/
@[stacks 05U0 "termwise mapped filtered-injective graded-piece map"]
noncomputable abbrev termwiseComplexMap
    {I J : CochainComplex.FilteredInjectivePlus A} (f : I ⟶ J) (p : ℤ) :
    termwiseComplex F I p ⟶ termwiseComplex F J p :=
  (F.mapHomologicalComplex (up ℤ)).map
    (((FilteredObject.Finite.Plus.GradedPiece.cochain A p).map f.hom).hom)

end GradedPiece

end CochainComplex.FilteredInjectivePlus.Map
