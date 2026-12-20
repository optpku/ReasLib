/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Bounded
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Naturality
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Naturality of the bounded-below cochain functor

Natural transformations and natural isomorphisms of zero-morphism-preserving functors
act termwise on bounded-below cochain complexes.  The API records both functoriality and
the comparison with the ambient category of cochain complexes.
-/

noncomputable section

open CategoryTheory
open CategoryTheory.Limits
open ComplexShape

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor.Cochain.Plus

variable {C : Type u₁} {D : Type u₂}
  [Category.{v₁} C] [Category.{v₂} D]
  [HasZeroMorphisms C] [HasZeroMorphisms D]
  {F G H : C ⥤ D}
  [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
  [H.PreservesZeroMorphisms]

/-- A natural transformation of zero-morphism-preserving functors acts on
bounded-below cochain complexes. -/
@[stacks 014X "bounded-below cochain natural transformation"]
def natTrans (α : F ⟶ G) :
    F.mapCochainComplexPlus ⟶ G.mapCochainComplexPlus :=
  (CochainComplex.plus D).liftNatTrans
    (fun K => (F.mapCochainComplexPlus.obj K).property)
    (fun K => (G.mapCochainComplexPlus.obj K).property)
    (Functor.whiskerLeft (CochainComplex.Plus.ι C)
      (NatTrans.mapHomologicalComplex α (up ℤ)))

/-- A natural isomorphism of zero-morphism-preserving functors acts on bounded-below
cochain complexes. -/
@[stacks 014X "bounded-below cochain natural isomorphism"]
def natIso (e : F ≅ G) :
    F.mapCochainComplexPlus ≅ G.mapCochainComplexPlus :=
  (CochainComplex.plus D).liftNatIso
    (fun K => (F.mapCochainComplexPlus.obj K).property)
    (fun K => (G.mapCochainComplexPlus.obj K).property)
    (Functor.isoWhiskerLeft (CochainComplex.Plus.ι C)
      (NatIso.mapHomologicalComplex e (up ℤ)))

end CategoryTheory.Functor.Cochain.Plus
