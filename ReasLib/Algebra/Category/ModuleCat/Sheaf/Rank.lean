/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.LinearAlgebra.Dimension.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Stalk
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank
import Mathlib.Tactic.CrossRefAttribute

/-!
# Stalk ranks of sheaves of modules

The rank of a module-sheaf stalk is canonical for any sheaf of commutative rings on a
topological space. Local freeness supplies the locally constant specification, while finite
local freeness of fixed rank identifies the function with a constant natural-valued rank.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace SheafOfModules

variable {X : TopCat.{u}} {𝒪 : X.Sheaf CommRingCat.{u}}

/-- The extended-natural rank of the stalk of a sheaf of modules. -/
@[stacks 01C9 "canonical stalk-rank function"]
noncomputable def rankAtStalk
    (F : SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm 𝒪)) (x : X) : ℕ∞ :=
  Cardinal.toENat
    (Module.rank (𝒪.presheaf.stalk x)
      (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) F.val.presheaf x))

/-- A function is a rank function for `F` when it is locally constant and records the
cardinality of every local free basis. -/
@[stacks 01C9 "rank-function specification"]
def IsRankFunction
    (F : SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm 𝒪))
    (rank : X → ℕ∞) : Prop :=
  IsLocallyConstant rank ∧
    ∀ (x : X) (U : Opens X) (_ : x ∈ U) (I : Type u),
      Nonempty
          (F.over U ≅
            (SheafOfModules.free.{u} I :
              SheafOfModules.{u}
                ((TopCat.Sheaf.ringSheafOfComm 𝒪).over U))) →
        rank x = ENat.card I

namespace IsRankFunction

end IsRankFunction

namespace IsLocallyFree

end IsLocallyFree

namespace IsFiniteLocallyFreeOfRank

end IsFiniteLocallyFreeOfRank

end SheafOfModules
