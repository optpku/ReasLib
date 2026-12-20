/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# Pointwise étale scheme morphisms

This file defines étaleness at a point using compatible affine neighborhoods
and the induced map on coordinate rings.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry
namespace Scheme.Hom

variable {X S : Scheme.{u}}

/-- A scheme morphism is étale at `x` when there are compatible affine neighborhoods of `x`
and its image for which the induced map on coordinate rings is étale. -/
def EtaleAt (f : X ⟶ S) (x : X) : Prop :=
  ∃ V : S.affineOpens, ∃ U : X.affineOpens,
    x ∈ (U : X.Opens) ∧ ∃ e : (U : X.Opens) ≤ f ⁻¹ᵁ (V : S.Opens),
      (f.appLE (V : S.Opens) (U : X.Opens) e).hom.Etale

end Scheme.Hom
end AlgebraicGeometry
