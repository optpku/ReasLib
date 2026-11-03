/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupScheme.Subgroup
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Reduced.Product
public import ReasLib.AlgebraicGeometry.Scheme.Reduction.Over

/-!
# Reduction of group schemes over perfect fields

The reduction of a group scheme over a perfect field inherits its group
operations by the universal property of reduction.
-/

@[expose] public section

open CategoryTheory CategoryTheory.CartesianMonoidalCategory
  CategoryTheory.MonoidalCategory CategoryTheory.MonObj

noncomputable section

universe u

namespace AlgebraicGeometry.Over

variable {k : Type u} [Field k] [PerfectField k]
variable (G : Over (Spec (.of k))) [GrpObj G]

end AlgebraicGeometry.Over
