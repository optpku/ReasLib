/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits

universe u v

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
variable (M : C) (d₀ d₁ : M ⟶ M)
variable (hd₀d₁ : d₀ ≫ d₁ = 0) (hd₁d₀ : d₁ ≫ d₀ = 0)

/- 12.11.2.1 [02MW]: two endomorphisms with zero composites determine the canonical
`ZMod 2`-indexed cochain complex with constant object `M` and alternating differentials. -/

/- The reusable owner exposes both degree objects and both differentials directly. -/

end CategoryTheory
