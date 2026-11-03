/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.OpenSubgroupoid
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient.SmallFunctoriality
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient.Algebraic
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale

/-!
# Quotient morphisms of open wide subgroupoids

The canonical inclusion of an open wide subgroupoid induces a representable,
surjective, étale morphism between algebraic quotient stacks when the ambient
source and target maps are flat and locally of finite presentation.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace.OpenSubgroupoid

end AlgebraicGeometry.GroupoidAlgebraicSpace.OpenSubgroupoid
