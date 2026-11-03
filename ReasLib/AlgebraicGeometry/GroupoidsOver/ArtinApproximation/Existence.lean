/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Groupoids.Base
public import ReasLib.RingTheory.Regular.GRing
public import ReasLib.AlgebraicGeometry.GroupoidsOver.LimitPreservingOnObjects
public import ReasLib.AlgebraicGeometry.GroupoidsOver.ArtinApproximation
import Mathlib.Tactic.CrossRefAttribute

/-!
# Artin approximation for categories fibred in groupoids

If `S` is locally Noetherian, `𝒪_{S,s}` is a G-ring, and `p : X ⟶ (Sch/S)_fppf`
is limit preserving on objects, then complete local objects of `X` with residue
field of finite type over `S` admit finite type approximations at every positive
order.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry IsLocalRing
open AlgebraicGeometry.Groupoids.Hom
open FiberedCategoryOver.Groupoids

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver.ArtinApproximation

end AlgebraicGeometry.GroupoidsOver.ArtinApproximation
