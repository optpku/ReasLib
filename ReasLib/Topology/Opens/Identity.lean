/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Category.TopCat.Opens

/-!
# The identity functor on open sets

A continuous self-map that pulls each open set back to itself induces a
canonical natural isomorphism from its inverse-image functor to the
identity functor on open sets. Its components are the isomorphisms
given by the corresponding equalities of open sets.
-/

@[expose] public section

open CategoryTheory TopologicalSpace TopCat

noncomputable section

universe u

namespace TopologicalSpace.Opens

/-- The functor `Opens.map g` is canonically isomorphic to the identity on opens whenever
`g` pulls every open set back to itself. -/
def mapIsoIdOfPreimageEq {X : TopCat.{u}} (g : X ⟶ X)
    (hg : ∀ U : Opens X, (Opens.map g).obj U = U) :
    Opens.map g ≅ 𝟭 (Opens X) :=
  NatIso.ofComponents (fun U ↦ eqToIso (hg U)) (fun {_ _} _ ↦ Subsingleton.elim _ _)

end TopologicalSpace.Opens
