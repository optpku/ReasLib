/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.Algebra.Homology.CochainComplexPlus
public import Mathlib.Algebra.Homology.TotalComplex
public import ReasLib.CategoryTheory.Sites.AbelianSheaf

/-!
# Čech complexes of simplicial objects over a site object

Evaluation on the sources of a simplicial object in a slice category gives a cosimplicial
abelian group. Its alternating coface complex extends by zero to integer degrees and gives
the rows of a double complex for complex-valued coefficients.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open ComplexShape

noncomputable section

universe w v u

namespace CategoryTheory.SimplicialObject.Cech

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {U : C}

/-- The nonnegative Čech complex functor evaluates a sheaf on each simplicial source and
uses the alternating sum of coface maps as differential. -/
def complexFunctor (K : SimplicialObject (Over U)) :
    Sheaf J AddCommGrpCat.{w} ⥤ CochainComplex AddCommGrpCat.{w} ℕ :=
  sheafToPresheaf J AddCommGrpCat.{w} ⋙
    (Functor.whiskeringLeft SimplexCategory Cᵒᵖ AddCommGrpCat.{w}).obj
      (K ⋙ Over.forget U).rightOp ⋙
    AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{w}

/-- The integer-indexed Čech row is the extension by zero of the nonnegative Čech complex. -/
abbrev rowFunctor (K : SimplicialObject (Over U)) :
    Sheaf J AddCommGrpCat.{w} ⥤ CochainComplex AddCommGrpCat.{w} ℤ :=
  complexFunctor K ⋙ embeddingUpNat.extendFunctor AddCommGrpCat.{w}

end CategoryTheory.SimplicialObject.Cech
