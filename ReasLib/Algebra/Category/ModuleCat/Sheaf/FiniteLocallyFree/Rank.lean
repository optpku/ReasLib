/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Constant Rank for Finite Locally Free Module Sheaves

Fixed rank is owned at Mathlib's `SheafOfModules.LocalGeneratorsData` layer for modules over an
arbitrary sheaf of rings. Restriction and cover characterizations belong to ringed-site bridge
modules.
-/

@[expose] public section

open CategoryTheory Limits

universe u v w x

namespace SheafOfModules

namespace LocalGeneratorsData

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {R : Sheaf J RingCat.{w}}
variable [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
variable [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Local free-generator data has rank `r` when every local basis-indexing type is equivalent
to `Fin r`. This is the fixed-rank refinement of Mathlib's `IsLocallyFreeData`. -/
@[stacks 0409 "fixed-rank local-generator data"]
class IsFreeOfRank {M : SheafOfModules.{w} R}
    (q : M.LocalGeneratorsData.{x}) (r : ℕ) : Prop extends q.IsLocallyFreeData where
  /-- Every local basis has exactly `r` elements. -/
  equivFin (i : q.I) : Nonempty ((q.generators i).I ≃ Fin r)

end LocalGeneratorsData

section Rank

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {R : Sheaf J RingCat.{w}}
variable [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
variable [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- A module sheaf has finite local rank `r` when it admits Mathlib local-generator data which is
locally free of rank `r`. -/
@[stacks 0409 "(1)", stacks 01C6 "(3)"]
class IsFiniteLocallyFreeOfRank (r : ℕ) (M : SheafOfModules.{w} R) : Prop
    extends IsFiniteLocallyFree M where
  /-- A common rank-`r` local-free datum. -/
  exists_rank_data : ∃ q : M.LocalGeneratorsData.{u}, q.IsFreeOfRank r

section Free

variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

end Free

end Rank

namespace IsFiniteLocallyFreeOfRank

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {R : Sheaf J RingCat.{w}}
variable [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
variable [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]

end IsFiniteLocallyFreeOfRank

end SheafOfModules
