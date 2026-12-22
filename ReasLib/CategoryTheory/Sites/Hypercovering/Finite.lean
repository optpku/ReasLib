/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.Finite.Sum
public import ReasLib.CategoryTheory.Sites.Family.FormalCoproduct.Adjoin
public import ReasLib.CategoryTheory.Sites.Family.FormalCoproduct.Basis
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Matching.Map
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import ReasLib.CategoryTheory.Sites.Family.FormalCoproduct.Covering

/-!
# Finite basis coverings and hypercoverings

This leaf combines the independent basis-covering and finite-index conditions on a fixed-target
formal coproduct family. It provides the closure calculation for adjoining one basis arrow and
the existence theorem for degreewise finite basis-valued hypercoverings.
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open Limits
open SemiRepresentableFamily
open scoped CategoryTheory.SemiRepresentableFamily

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

namespace Limits
namespace FormalCoproduct

variable {U : C}

/-- A fixed-target formal coproduct over `X` is a finite `B`-basis covering family when it is a
basis covering family for `J.toPrecoverage` and has finite index type. -/
@[stacks 094K "finite basis covering family"]
def IsFiniteBasisCovering
    (J : GrothendieckTopology C) (B : Set C)
    (𝒰 : FormalCoproduct.{w} (CategoryTheory.Over U)) : Prop :=
  𝒰.IsBasisCovering J.toPrecoverage B ∧ Finite 𝒰.index

end FormalCoproduct
end Limits

open SemiRepresentableFamily.OverFamily

namespace Hypercovering

variable [HasPullbacks C]

end Hypercovering

end CategoryTheory
