/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.CategoryTheory.Fibered.Groupoids.Presheaf.BaseChange
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Basic

/-!
# Base change for pushforward of presheaves on categories fibred in groupoids

A two-cartesian square over a scheme gives the canonical base-change isomorphism,
functorial in the presheaf. Pointwise Kan existence records the objectwise limits
used to define the pushforwards at the chosen coefficient universe.
-/

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids (toFunctor total)
open scoped Bicategory

universe u w

/- Lemma 96.5.1: In a two-cartesian square of categories fibred in groupoids over
`S`, there is a canonical isomorphism `g⁻¹ f_* ≅ f'_* (g')⁻¹`, functorial in the
presheaf on `X`. -/

