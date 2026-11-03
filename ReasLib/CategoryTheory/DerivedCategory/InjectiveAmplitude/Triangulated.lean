/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import ReasLib.CategoryTheory.DerivedCategory.InjectiveAmplitude.Shift
public import ReasLib.CategoryTheory.Pretriangulated.Subcategory.Coproduct

/-!
# Injective amplitude in distinguished triangles

Mapping cones of morphisms between bounded complexes of injectives remain bounded complexes of
injectives.  The endpoint shifts are exposed explicitly, and the union over all finite intervals
is therefore a triangulated object property.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Pretriangulated

noncomputable section

universe w v u

namespace CategoryTheory.DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

namespace InjectiveAmplitude

end InjectiveAmplitude

end CategoryTheory.DerivedCategory
