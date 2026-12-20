/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.MonCat.Colimits
public import Mathlib.CategoryTheory.Monad.Limits

/-!
# Colimits of groups

The category of groups is cocomplete because it is a coreflective subcategory of monoids.
-/

universe u

open CategoryTheory Limits

/-- The forgetful functor from groups to monoids is coreflective via the canonical adjunction. -/
noncomputable instance GrpCat.coreflectiveForget₂Mon : Coreflective (forget₂ GrpCat MonCat) :=
  Coreflective.mk MonCat.units GrpCat.forget₂MonAdj

/-- The category of groups is cocomplete because it is a coreflective subcategory of monoids. -/
noncomputable instance GrpCat.hasColimits : HasColimits GrpCat :=
  hasColimits_of_coreflective (forget₂ GrpCat MonCat)
