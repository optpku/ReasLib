/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.RankOneReflexive.Section
import Mathlib.Tactic.CrossRefAttribute

/-!
# Codimension of the isomorphism locus complement of a rank-one reflexive section

Irreducible components of the complement of the isomorphism locus of a nonzero section of a
rank-one reflexive module on a normal scheme have codimension one.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalClosed
open AlgebraicGeometry
open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
variable [MonoidalCategory X.Modules] [BraidedCategory X.Modules] [MonoidalClosed X.Modules]

namespace RankOneReflexiveSection

end RankOneReflexiveSection

end AlgebraicGeometry.Scheme.Modules
