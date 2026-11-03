/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.Smooth.TangentCriterion
import StacksCheckRecall

/-!
# Smoothness of a map of deformation categories

A morphism of deformation categories is smooth if and only if its differential on
tangent spaces is surjective and lifts along small extensions exist whenever they
exist for the image object.
-/

open CategoryTheory
open scoped Bicategory

universe u v w

/- Lemma 90.20.3: A morphism of deformation categories is smooth if and only if
its tangent differential is surjective and objects lift along small extensions
whenever their images lift. -/

