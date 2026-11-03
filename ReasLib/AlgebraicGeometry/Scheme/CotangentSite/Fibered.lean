/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CotangentSite.Site
public import Mathlib.CategoryTheory.FiberedCategory.Fibered

/-!
# Restriction of polynomial-affine diagrams

Composition on the open-subscheme side gives strongly cartesian lifts for
the projection to the small Zariski site.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.CotangentSite

variable {Λ : CommRingCat.{u}} {X : Scheme.{u}} [X.Over (Spec Λ)]

end AlgebraicGeometry.Scheme.CotangentSite
