/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup.Codimension
public import ReasLib.AlgebraicGeometry.BivariantClass.ComponentRestriction
public import ReasLib.AlgebraicGeometry.ChowGroup.Relative.Reindex
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.ChernCharacter
public import Mathlib.Algebra.Group.Pi.Lemmas

/-!
# Cap product imports for codimension-graded Chow groups

This module brings together the codimension grading and its fundamental
class with open restriction of bivariant classes and reindexing of relative
Chow groups. It also re-exports the Chern character setting for applying
operational classes to Chow groups.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.ChowGroup.Codimension

open BivariantClass

variable {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
variable {X : Over S} [LocallyOfFiniteType X.hom]

end AlgebraicGeometry.ChowGroup.Codimension
