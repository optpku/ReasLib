/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Formally smooth scheme morphisms

A scheme morphism is formally smooth when all of its induced maps on compatible affine
coordinate rings are formally smooth.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- A scheme morphism is formally smooth when every induced map on compatible affine
coordinate rings is formally smooth. -/
class FormallySmooth (f : X ⟶ Y) : Prop where
  /-- The induced ring map on compatible affine opens is formally smooth. -/
  formallySmooth_appLE (f) :
    ∀ {U : Y.Opens} (_ : IsAffineOpen U) {V : X.Opens} (_ : IsAffineOpen V)
      (e : V ≤ f ⁻¹ᵁ U), (f.appLE U V e).hom.FormallySmooth

namespace Scheme.Hom

/-- Formal smoothness supplies formal smoothness of the induced map on compatible affine
coordinate rings. -/
alias formallySmooth_appLE := FormallySmooth.formallySmooth_appLE

end Scheme.Hom

namespace FormallySmooth

end FormallySmooth

end AlgebraicGeometry
