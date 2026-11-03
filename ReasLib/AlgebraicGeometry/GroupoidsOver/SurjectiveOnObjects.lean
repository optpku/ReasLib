/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Basic
public import ReasLib.CategoryTheory.Fibered.Representable.Slice.Map
public import ReasLib.CategoryTheory.Fibered.BasedCategory.InGroupoids.PseudoPullback
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Basic

/-!
# 1-morphisms of groupoid fibrations that are surjective on objects

A 1-morphism of categories fibred in groupoids over `(Sch/S)_fppf` is surjective
on objects when every object of the target over the spectrum of a field lifts
after a field extension over `S`.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

namespace AlgebraicGeometry.Groupoids.Hom

namespace SurjectiveOnObjects

end SurjectiveOnObjects

end AlgebraicGeometry.Groupoids.Hom
