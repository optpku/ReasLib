/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.BaseChange.Set
public import Mathlib.AlgebraicGeometry.Cover.MorphismProperty
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact

/-!
# Étale covers with geometrically connected factorizations

For a morphism `X ⟶ S`, `HasConnectedFactorizationCover` requires every small
étale object over `X` to admit an étale cover whose members factor over `S`
through small étale objects over `S`. The map from each cover member to the
corresponding object over `S` is quasi-compact and has geometrically connected
fibers.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

/-- Every small étale object over `X` admits an étale cover whose maps to `S`
factor through étale objects over `S` by quasi-compact morphisms with
geometrically connected fibres. -/
def HasConnectedFactorizationCover {X S : Scheme.{u}} (f : X ⟶ S) : Prop :=
  ∀ U : X.Etale, ∃ 𝒰 : U.left.Cover.{u} (precoverage @Etale),
    ∀ i : 𝒰.I₀, ∃ (V : S.Etale) (φ : 𝒰.X i ⟶ V.left),
      QuasiCompact φ ∧ GeometricallyConnected φ ∧ φ ≫ V.hom = 𝒰.f i ≫ U.hom ≫ f

namespace BaseChange

variable {X Y S T : Scheme.{u}}

end BaseChange

end AlgebraicGeometry.Scheme.Etale

end
