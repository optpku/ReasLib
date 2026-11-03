/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.KanExtension.Pointwise
public import ReasLib.AlgebraicTopology.SimplicialSet.Truncated.SkeletonULift
public import ReasLib.AlgebraicTopology.SimplicialObject.Copower.ConstHom
public import ReasLib.AlgebraicTopology.SimplicialObject.Copower.Functor.Constant
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Skeletons and simplicial copowers

This file owns the canonical comparison between the skeleton of a copower by a constant
simplicial object and the copower indexed by the skeleton.  Its Hom equivalence is assembled
from the skeleton adjunctions and the constant-source tensor-hom equivalences.  The objectwise
comparison is packaged naturally in both the constant-object and indexing variables.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

noncomputable section

universe w v u

namespace CategoryTheory.SimplicialObject

variable {C : Type u} [Category.{v} C]

namespace copower

namespace truncation

section SkeletonIndex

variable (n : ℕ) (U : SSet.{w}) (X : C)
variable [HasCopower U ((const C).obj X)]
variable [HasCopower ((SSet.sk n).obj U) ((const C).obj X)]

end SkeletonIndex

end truncation

namespace skeleton

section SkeletonComparison

variable (n : ℕ)
variable [SimplicialObject.Truncated.HasSkeletons C n]
variable (U : SSet.{w}) (X : C)
variable [hU : HasCopower U ((const C).obj X)]
variable [hskU : HasCopower ((SSet.sk n).obj U) ((const C).obj X)]

namespace iso

end iso

end SkeletonComparison

namespace object

section ObjectComparison

variable (n : ℕ) [SimplicialObject.Truncated.HasSkeletons C n]
variable (U : SSet.{w})
variable [HasConstCopowers U C]
variable [HasConstCopowers ((SSet.sk n).obj U) C]

namespace natIso

end natIso

end ObjectComparison

end object

namespace iso

section IndexNaturality

variable (n : ℕ) [SimplicialObject.Truncated.HasSkeletons C n]
variable (U : SSet.{w}) (X : C)
variable [copowerU : HasCopower U ((SimplicialObject.const C).obj X)]
variable [copowerSkU : HasCopower ((SSet.sk n).obj U) ((SimplicialObject.const C).obj X)]

end IndexNaturality

end iso

namespace index

section IndexComparison

variable (n : ℕ) [SimplicialObject.Truncated.HasSkeletons C n]
variable (X : C) [((SimplicialObject.const C).obj X).HasCopowersOf]

namespace natIso

end natIso

end IndexComparison

end index

end skeleton

end copower

end CategoryTheory.SimplicialObject
