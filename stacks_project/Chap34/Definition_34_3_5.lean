/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.ChosenPresentation
import StacksCheckRecall

@[expose] public section

universe u v

#check (CategoryTheory.Pretopology.{v, u} :
  (C : Type u) → [CategoryTheory.Category.{v} C] →
    [CategoryTheory.Limits.HasPullbacks C] → Type (max u v))

/- Definition 34.3.5: a big Zariski site is a chosen small category of schemes
identified with a category `Sch_α` supplied by Tag 000J, with selected seed
schemes and coverings as in Tag 000X. -/

