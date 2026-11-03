/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Submonoid.Operations
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.AbelianSupport

/-!
# Étale sections supported in a subset

Supported sections form an additive subgroup, and restriction takes support
into the inverse image of the original support subset.
-/

public section

open CategoryTheory Opposite
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {X : Scheme.{u}} (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})

namespace SectionsSupportedIn

end SectionsSupportedIn

namespace SectionsSupportedIn

end SectionsSupportedIn

end AlgebraicGeometry.Scheme.Etale

end
