/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Specialization.Derived

open AlgebraicGeometry Scheme CategoryTheory CategoryTheory.Limits Opposite

universe u

@[expose] public section

noncomputable section

variable {S : Scheme.{u}} (s t : GeometricPoint S)

/- Remark 59.75.2 (Yet another description of sp) (1): the comparison of strict
henselizations is the unique over-S morphism preserving the prescribed geometric point. -/

variable (F : Sheaf S.smallEtaleTopology (Type (u + 1)))

/- Remark 59.75.2 (Yet another description of sp) (2): independently constructed
geometric specialization agrees with genuine sections pullback along the canonical
comparison, under the canonical closed-point germ identifications. -/

variable [HasSheafify S.smallEtaleTopology AddCommGrpCat.{u + 1}]
variable [IsGrothendieckAbelian (Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1})]
variable (K : DerivedCategory (Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1}))

/- Remark 59.75.2 (Yet another description of sp) (3): exact localization identifies
specialization with genuine derived sections pullback for every unbounded K, without
boundedness, supplied comparison isomorphisms, or injective-preservation assumptions. -/

end
