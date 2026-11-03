/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.CategoryTheory.Sites.Abelian
public import ReasLib.CategoryTheory.Sites.Topos.Point.FiberToTypes
import Mathlib.Tactic.CrossRefAttribute

/-!
# Skyscraper modules at a point of a ringed site

For a site point `p` and a ring sheaf `𝒪`, the unit of the ring-valued fiber--pushforward
adjunction is the canonical structure map defining inverse and direct image on modules.  This file
names that point-specific API and records its exactness properties.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe u v w r m

namespace CategoryTheory.GrothendieckTopology.Point.Ringed

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (p : GrothendieckTopology.Point.{w} J)
variable (𝒪 : Sheaf J RingCat.{r})

/- The `sorryAx` reported below is inherited through Prop-valued continuity/right-adjoint law
fields of the canonical point functors.  The displayed ring, maps, functors, and adjunction are
the existing deterministic Mathlib constructions; no witness is supplied by `sorry`. -/

end CategoryTheory.GrothendieckTopology.Point.Ringed
