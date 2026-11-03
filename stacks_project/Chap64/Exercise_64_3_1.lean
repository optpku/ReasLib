/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Sheaf.Cohomology.IdentityOnOpens
import StacksCheckRecall

/-!
# Identity-on-opens self-maps act as the identity on sheaf cohomology

If a continuous self-map of a space induces the identity functor on opens, then
pullback of abelian sheaves is canonically the identity functor, and the induced
endomorphism of objectwise sheaf cohomology is the identity.
-/

@[expose] public section

open CategoryTheory TopologicalSpace TopCat

universe u

/- Exercise 64.3.1: if `g : X ⟶ X` is a continuous self-map with
`(Opens.map g).obj U = U` for every open `U` of `X` (equivalently `g ⁻¹' U = U`
as sets; see `Opens.map_obj_eq_iff`), then `g` induces the identity on sheaf
cohomology of `X` for an arbitrary abelian sheaf. -/

