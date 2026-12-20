/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.OpenImmersion
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.AlgebraicGeometry.Morphisms.Integral

/-!
# Property (C) for morphisms of schemes

A morphism `X ⟶ Y` has Property (C) if every small étale object `U ⟶ X`
admits a surjective morphism over `X` from `X ×_Y V` for some small
étale object `V ⟶ Y`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Etale.SmallToBig

/-- Property (C) for a scheme morphism: every small étale object over the
source is covered by the pullback of a small étale object over the target. -/
def hasPropertyC {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop :=
  ∀ (U : X.Etale),
    ∃ (V : Y.Etale) (h : pullback f V.hom ⟶ U.left),
      Surjective h ∧ h ≫ U.hom = pullback.fst f V.hom

end AlgebraicGeometry.Scheme.Etale.SmallToBig
