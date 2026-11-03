/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Acyclic.Basic
public import ReasLib.CategoryTheory.ObjectProperty.Cover
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Acyclicity from Resolution Classes

This module supplies source-independent criteria making the members of a resolution class
acyclic for bounded derived functors. The class is expressed using the canonical object-property
cover conditions, rather than a chapter-specific resolution package.
-/

open CategoryTheory.Limits
open CategoryTheory.ObjectProperty

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

section

variable {𝒜 : Type u₁} {ℬ : Type u₂}
  [Category.{v₁} 𝒜] [Category.{v₂} ℬ]
  [Abelian 𝒜] [Abelian ℬ] [HasDerivedCategory.{w} ℬ]
  (F : 𝒜 ⥤ ℬ) [F.Additive]

end

end CategoryTheory.Functor
