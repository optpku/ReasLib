/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Morphism.AffineOpenBasis
import ReasLib.AlgebraicGeometry.Scheme.Differentials.Affine
import StacksCheckRecall

open CategoryTheory Opposite
open scoped AlgebraicGeometry RelativeDerivation

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}} (f : X ⟶ S)

/- Remark 29.32.6: the affine opens `U ⊆ X` that map into an affine open of `S` form a basis
for the topology on `X`. On each compatible affine pair, sections of `Ω[f.toShHom]` are
canonically linearly equivalent to the Kähler differentials of the induced map on sections. -/

variable (U : X.Opens) (V : S.Opens)
  (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : U ≤ f ⁻¹ᵁ V)

end AlgebraicGeometry
