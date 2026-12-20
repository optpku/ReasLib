/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Small
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

/-!
# Pullback of small étale sheaves of sets

A morphism of schemes induces a base-change functor on their small étale sites.
The associated sheaf pullback takes a set-valued sheaf on the target scheme
to a set-valued sheaf on the source scheme.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.EtaleSheaf

/-- Pullback of Type-valued sheaves along a morphism of small étale sites. -/
noncomputable abbrev pullback {X Y : Scheme.{u}} (f : X ⟶ Y) :
    Sheaf Y.smallEtaleTopology (Type (u + 1)) ⥤
      Sheaf X.smallEtaleTopology (Type (u + 1)) :=
  (smallEtalePullback f).sheafPullback (Type (u + 1))
    Y.smallEtaleTopology X.smallEtaleTopology

end AlgebraicGeometry.Scheme.EtaleSheaf
