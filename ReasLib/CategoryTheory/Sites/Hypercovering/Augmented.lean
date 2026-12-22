/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Limits.FormalCoproducts.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Matching.Map
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import ReasLib.CategoryTheory.Sites.Family.FormalCoproduct.Singleton
public import ReasLib.CategoryTheory.Sites.Family.FormalCoproduct.Covering
public import ReasLib.CategoryTheory.Sites.MorphismProperty.Covering
import Mathlib.Tactic.CrossRefAttribute

/-!
# Hypercoverings from augmented simplicial objects

An augmented simplicial object first defines a simplicial object in a slice category.  Its
relative matching maps give the topology-independent owner of the source conditions; applying the
singleton-family inclusion then compares this owner with site-theoretic hypercoverings.
-/

@[expose] public section

noncomputable section

universe w v u

namespace CategoryTheory.SimplicialObject.Augmented

open Opposite Limits
open scoped CategoryTheory.SemiRepresentableFamily Simplicial

variable {C : Type u} [Category.{v} C] [HasPullbacks C]
variable {J : GrothendieckTopology C}

/-- The degree-zero singleton family associated to an augmented simplicial object. -/
abbrev zeroFamily (A : SimplicialObject.Augmented C) :
    SemiRepresentableFamily.OverFamily.{v, u, w} A.right :=
  SemiRepresentableFamily.OverFamily.singleton A.zeroMap

namespace IsHypercovering

end IsHypercovering

end CategoryTheory.SimplicialObject.Augmented
