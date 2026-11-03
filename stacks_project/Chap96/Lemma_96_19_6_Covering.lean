/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Covering

/-!
# Coverings by the essential image of a 1-morphism

This source-facing file preserves the historical covering API for downstream
chapter files while the declarations themselves live in ReasLib.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory FiberedCategoryOver.Groupoids
open scoped Bicategory

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} {U X : GroupoidsOver S}

#check (coversByEssentialImage : (U ⟶ X) → StandardTopology → Prop)

end AlgebraicGeometry.GroupoidsOver
