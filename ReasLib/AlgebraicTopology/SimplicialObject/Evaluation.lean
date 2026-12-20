/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
public import ReasLib.AlgebraicTopology.SimplicialObject.HomotopyEquiv
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Evaluation on Cosimplicial Objects

This module gives the simplicial and derived evaluation constructions attached to a
cosimplicial object, together with the pointlike mapping-space condition used by descent and
cohomological descent arguments.
-/

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicTopology
open ComplexShape
open Opposite
open SSet.stdSimplex (isTerminalObj₀)
open scoped CategoryTheory Simplicial

noncomputable section

universe u v w u' v'

namespace CategoryTheory

namespace Functor

variable {C : Type u} [Category.{v} C]
variable {C' : Type u'} [Category.{v'} C']

/-- Reindex a cosimplicial object along `u : C' ⥤ C`. -/
@[stacks 08QA "cosimplicial reindexing"]
abbrev mapCosimplicialObject (u : C' ⥤ C) (Ubullet : CosimplicialObject C') :
    CosimplicialObject C :=
  ((CosimplicialObject.whiskering C' C).obj u).obj Ubullet

end Functor

namespace CosimplicialObject

namespace Pointlike

variable {C : Type u} [Category.{v} C]

/-- The simplicial set of morphisms from the cosimplicial object `Ubullet` to `U`. -/
@[stacks 08Q9 "cosimplicial mapping simplicial set"]
abbrev homSSet (Ubullet : CosimplicialObject C) (U : C) :
    SSet.{v} :=
  ((Functor.whiskeringLeft SimplexCategoryᵒᵖ Cᵒᵖ (Type v)).obj
      ((cosimplicialSimplicialEquiv C).functor.obj (op Ubullet))).obj
    (yoneda.obj U)

/-- Every mapping simplicial set from `Ubullet` is homotopy equivalent to `Δ[0]`. -/
@[stacks 08Q9 "pointlike cosimplicial mapping spaces"]
def HasHomSpaces (Ubullet : CosimplicialObject C) : Prop :=
  ∀ U : C,
    Nonempty (SimplicialObject.HomotopyEquiv
      (homSSet Ubullet U)
      (Δ[0] : SSet))

end Pointlike

namespace Evaluation

variable {C : Type u} [Category.{v} C]
variable (A : Type w) [Category A] [Abelian A]

/-- Evaluation of an `A`-valued presheaf on a cosimplicial object, as a simplicial object of
`A`. -/
@[stacks 08Q9 "cosimplicial evaluation as a simplicial object"]
abbrev simplicial
    (Ubullet : CosimplicialObject C) :
    (Cᵒᵖ ⥤ A) ⥤ SimplicialObject A :=
  (Functor.whiskeringLeft SimplexCategoryᵒᵖ Cᵒᵖ A).obj
    ((cosimplicialSimplicialEquiv C).functor.obj (op Ubullet))

section ColimitAugmentation

variable [HasColimitsOfShape Cᵒᵖ A]

end ColimitAugmentation

/-- The chain complex obtained by applying the alternating-face construction after evaluation on
a cosimplicial object. -/
@[stacks 08Q9 "cosimplicial evaluation complex"]
abbrev complex (Ubullet : CosimplicialObject C) :
    (Cᵒᵖ ⥤ A) ⥤ ChainComplex A ℕ :=
  simplicial A Ubullet ⋙ alternatingFaceMapComplex A

variable [HasDerivedCategory A]

/-- The derived-category realization of cosimplicial evaluation. -/
@[stacks 08Q9 "derived cosimplicial evaluation"]
noncomputable abbrev toDerived (Ubullet : CosimplicialObject C) :
    (Cᵒᵖ ⥤ A) ⥤ DerivedCategory A :=
  complex A Ubullet ⋙
    ComplexShape.embeddingDownNat.extendFunctor A ⋙ DerivedCategory.Q

section DerivedAugmentation

variable [HasColimitsOfShape Cᵒᵖ A]

end DerivedAugmentation

end Evaluation

end CosimplicialObject

end CategoryTheory
