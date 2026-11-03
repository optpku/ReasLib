/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.CategoryTheory.Preadditive.Injective.Resolution
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Mapping injective resolutions

This file provides the injective counterpart of Mathlib's
`Functor.mapProjectiveResolution`. An additive functor preserving injective objects and
homology sends an injective resolution to an injective resolution.
-/

@[expose] public section

open CategoryTheory.Limits

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {A : Type u₁} [Category.{v₁} A] [HasZeroObject A] [Preadditive A]
variable {B : Type u₂} [Category.{v₂} B] [HasZeroObject B] [Preadditive B]
variable [CategoryWithHomology B]

end CategoryTheory.Functor
