/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Morphism.UniversalHomeomorphism.Seminormalization
import StacksCheckRecall

open CategoryTheory CategoryTheory.Limits

universe u

/- Lemma 29.47.7: every scheme has an initial absolute weak normalization and an initial
seminormalization; the canonical maps from these initial objects characterize absolute weak
normality and seminormality, and every scheme morphism induces unique compatible maps between
the corresponding normalization objects. -/

#check
  (CategoryTheory.MorphismProperty.overObj
      (@AlgebraicGeometry.UniversalHomeomorphism :
        CategoryTheory.MorphismProperty AlgebraicGeometry.Scheme.{u}) :
    {X : AlgebraicGeometry.Scheme.{u}} →
      CategoryTheory.ObjectProperty (CategoryTheory.Over X))

#check
  (CategoryTheory.MorphismProperty.overObj_iff :
    ∀ {X : AlgebraicGeometry.Scheme.{u}} (Y : CategoryTheory.Over X),
      CategoryTheory.MorphismProperty.overObj
          (@AlgebraicGeometry.UniversalHomeomorphism :
            CategoryTheory.MorphismProperty AlgebraicGeometry.Scheme.{u}) Y ↔
        AlgebraicGeometry.UniversalHomeomorphism Y.hom)

#check
  (AlgebraicGeometry.Scheme.AbsoluteWeakNormalizationOver :
    AlgebraicGeometry.Scheme.{u} → Type (u + 1))

#check
  (AlgebraicGeometry.Scheme.seminormalizationOverProperty :
    (X : AlgebraicGeometry.Scheme.{u}) →
      CategoryTheory.ObjectProperty (CategoryTheory.Over X))

#check
  (AlgebraicGeometry.Scheme.SeminormalizationOver :
    AlgebraicGeometry.Scheme.{u} → Type (u + 1))

