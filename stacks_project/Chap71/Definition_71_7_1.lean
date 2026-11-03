/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.UniverseLift.Morphism
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Divisor.EffectiveCartier.AssociatedSheaf
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.MonoidalCategory

noncomputable section

universe u

/- Definition 71.7.1 (1): the invertible sheaf 𝒪_X(D) associated to an effective Cartier
divisor D ⊂ X is Hom_{𝒪_X}(I_D, 𝒪_X) = I_D^{⊗ -1}. -/

/- Definition 71.7.1 (2): the canonical section 1_D of 𝒪_X(D) corresponds to the inclusion
I_D ⟶ 𝒪_X. -/

/- Definition 71.7.1 (3): the negative sheaf 𝒪_X(-D) is 𝒪_X(D)^{⊗ -1} = I_D. -/

/- Definition 71.7.1 (4): for effective Cartier divisors D and D', the difference sheaf
𝒪_X(D - D') is 𝒪_X(D) ⊗ 𝒪_X(-D'). -/

