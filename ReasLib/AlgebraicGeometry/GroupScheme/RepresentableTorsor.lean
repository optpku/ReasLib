/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Sites.Canonical
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import ReasLib.AlgebraicGeometry.GroupScheme.Torsor
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.Subcanonical
public import ReasLib.CategoryTheory.Sites.Presheaf.Terminal

/-!
# Representable torsors over a scheme

For a scheme with a group scheme action, `IsSheafTorsor` requires a simply transitive
action and local existence of sections in the chosen standard topology. The latter
condition is expressed by local surjectivity of the map from the represented presheaf
to the terminal presheaf on the slice site.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.GroupScheme

/-- The represented action is simply transitive and locally nonempty for the selected
standard topology. -/
def IsSheafTorsor {S : Scheme.{u}} (τ : StandardTopology) (G : Grp (Over S))
    (X : Mod (Over S) G.X) : Prop :=
  Mod.IsPseudoTorsor X ∧
    Presheaf.IsLocallySurjective (τ.overTopology S)
      (terminal.from (yoneda.obj X.X))

namespace IsStandardTorsor

end IsStandardTorsor

end AlgebraicGeometry.GroupScheme
