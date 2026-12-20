/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.DividedPowers.CrystallineCompletion
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.CategoryTheory.Sites.Grothendieck
public import ReasLib.CategoryTheory.Sites.Chaotic

/-!
# The site of completed crystalline thickenings

The underlying category of the completed crystalline site is the opposite
of the category of completed crystalline thickenings of a target ring over
a divided-power base. Each thickening is a `p`-adically complete
divided-power ring surjecting onto the target. The module reexports the
chaotic Grothendieck topology, for which every presheaf is a sheaf.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w

variable {p : ℕ} [Fact (Nat.Prime p)]
variable {A : Type u} [CommRing A] {I : Ideal A} (γ : DividedPowers I)
variable [Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
variable {C : Type v} [CommRing C] (f : A →+* C)
variable (hIC : Ideal.map f I = (⊥ : Ideal C))
variable (h_pC : IsNilpotent (p : C))

namespace CompletedCris

/-- The opposite category of completed crystalline thickenings, endowed with the chaotic topology. -/
abbrev crisWedgeOppSite := (CompletedCrisObject p A I γ C f hIC h_pC)ᵒᵖ

end CompletedCris
