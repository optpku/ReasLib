/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Hom.LimitPreserving
public import ReasLib.AlgebraicGeometry.GroupoidsOver.LimitPreservingOnObjects.FinitePresentation

/-!
# Limit-preserving morphisms and finite presentation

For morphisms of categories fibred in groupoids representable by algebraic
spaces, limit preservation, limit preservation on objects, and local finite
presentation are equivalent.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.Groupoids.Hom

namespace LimitPreserving

end LimitPreserving

end AlgebraicGeometry.Groupoids.Hom
