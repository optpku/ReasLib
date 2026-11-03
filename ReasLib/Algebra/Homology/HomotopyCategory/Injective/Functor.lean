/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.HomotopyCategory.Injective.Resolution
public import ReasLib.CategoryTheory.Pretriangulated.Functor.TriangulatedStructure
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Functorial Injective Resolutions

This leaf records functorial properties of a bounded-below injective
resolution before any choice of derived-category localization.
-/

open CategoryTheory

universe v u

namespace CategoryTheory.HomotopyCategory.Plus.InjectiveResolutionFunctor

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]

end CategoryTheory.HomotopyCategory.Plus.InjectiveResolutionFunctor
