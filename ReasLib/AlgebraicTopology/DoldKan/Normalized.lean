/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicTopology.DoldKan.Normalized
public import Mathlib.CategoryTheory.Functor.EpiMono
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The normalized Moore projection

This module packages Mathlib's objectwise projector onto the normalized Moore complex as a
natural transformation. It is the variance-dual companion to `inclusionOfMooreComplex`.

@stack 019A
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u

namespace AlgebraicTopology

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The natural projection from alternating-face complexes to normalized Moore complexes. -/
@[stacks 019A "normalized Moore projection natural transformation"]
def projectionToMooreComplex (A : Type u) [Category.{v} A] [Abelian A] :
    alternatingFaceMapComplex A ⟶ normalizedMooreComplex A where
  app := DoldKan.PInftyToNormalizedMooreComplex
  naturality _ _ f := DoldKan.PInftyToNormalizedMooreComplex_naturality f

namespace normalizedMooreComplex

namespace inclusion

/-- The componentwise normalized Moore inclusion, equipped with its canonical retraction. -/
@[stacks 019A "normalized Moore component split monomorphism"]
def appSplitMono (U : SimplicialObject A) : SplitMono (inclusionOfMooreComplexMap U) :=
  DoldKan.splitMonoInclusionOfMooreComplexMap U

end inclusion

namespace projection

/-- The componentwise normalized Moore projection, equipped with its canonical section. -/
@[stacks 019A "normalized Moore component split epimorphism"]
def appSplitEpi (U : SimplicialObject A) :
    SplitEpi (DoldKan.PInftyToNormalizedMooreComplex U) where
  section_ := inclusionOfMooreComplexMap U
  id := (inclusion.appSplitMono U).id

end projection

end normalizedMooreComplex

end AlgebraicTopology
