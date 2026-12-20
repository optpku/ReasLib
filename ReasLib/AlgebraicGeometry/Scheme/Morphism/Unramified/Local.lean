/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Unramified.Basic

/-!
# Pointwise unramified scheme morphisms

This file owns the affine-neighborhood unramified and G-unramified predicates,
their global characterizations, and their quasi-finiteness consequences.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}} {f : X ⟶ S}

namespace Scheme.Hom

/-- A scheme morphism is unramified at `x` when it is unramified on compatible affine source and
target neighborhoods, with the source neighborhood containing `x`. -/
def UnramifiedAt (f : X ⟶ S) (x : X) : Prop :=
  ∃ V : S.affineOpens, ∃ U : X.affineOpens,
    x ∈ U.1 ∧ ∃ e : U.1 ≤ f ⁻¹ᵁ V.1,
      Unramified (f.resLE V.1 U.1 e)

/-- A scheme morphism is G-unramified at `x` when it is G-unramified on compatible affine source
and target neighborhoods, with the source neighborhood containing `x`. -/
def GUnramifiedAt (f : X ⟶ S) (x : X) : Prop :=
  ∃ V : S.affineOpens, ∃ U : X.affineOpens,
    x ∈ U.1 ∧ ∃ e : U.1 ≤ f ⁻¹ᵁ V.1,
      GUnramified (f.resLE V.1 U.1 e)

end Scheme.Hom

namespace Scheme.Hom

end Scheme.Hom

namespace Unramified

end Unramified

end AlgebraicGeometry
