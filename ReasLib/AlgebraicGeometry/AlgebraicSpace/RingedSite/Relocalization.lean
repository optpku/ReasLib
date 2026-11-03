/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.TwoMorphism.Arbitrary
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.PullbackLift
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.SpacesLocalization

/-! # Relocalization of spaces-étale ringed-topos morphisms

Commutative squares with étale vertical arrows identify conjugate morphisms with
localization at the canonical arrow into the base change.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite
open RingedSite.ToposHom

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {U V X Y : AlgebraicSpace S}
variable (p : U ⟶ X) (g : U ⟶ V) (f : X ⟶ Y) (q : V ⟶ Y)
variable [Etale p] [Etale q]

-- Local declaration justification (metaprogramming implementation): Export the private
-- component for use in the exposed natural isomorphism without adding a public component API.

-- Local declaration justification (metaprogramming implementation): The exposed natural
-- isomorphism uses a private component construction, keeping the pullback implementation private.

end AlgebraicGeometry.AlgebraicSpace
