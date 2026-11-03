/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.PullbackAdjunction
public import ReasLib.RingTheory.Pullback.Surjective
import Mathlib.Tactic.CrossRefAttribute

/-!
# Fibre-product adjunctions for surjective ring pullbacks

For the canonical square `B' = B ×_A A'` with `A' → A` surjective, the counit of the
fibre-product module adjunction is invertible, while each component of its unit is surjective.

@stack 07RU
-/

@[expose] public section

open CategoryTheory

universe u

noncomputable section

namespace CategoryTheory.ModuleCat.Pullback

variable {B A A' : Type u} [CommRing B] [CommRing A] [CommRing A']

end CategoryTheory.ModuleCat.Pullback
