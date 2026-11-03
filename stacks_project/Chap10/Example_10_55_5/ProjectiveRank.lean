/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.GrothendieckGroup.Rank.Domain
public import ReasLib.RingTheory.Polynomial.Equalizer.Finite
import StacksCheckRecall

/-!
# Generic rank over the equal-endpoint algebra

@stack 00JG
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

section

variable (k : Type u) [Field k]

/-- The ordinary finite rank of a projective module over the equal-endpoint algebra, viewed in
`ℤ` for compatibility with Grothendieck groups. -/
@[stacks 00JG "rank of an equal-endpoint projective module"]
noncomputable abbrev equalEndpointProjectiveRank
    (M : ModuleCat.FiniteProjective (Polynomial.equalEndpoint k)) : ℤ :=
  (Module.finrank (Polynomial.equalEndpoint k) M.obj : ℤ)

end

#check @equalEndpointProjectiveRank

