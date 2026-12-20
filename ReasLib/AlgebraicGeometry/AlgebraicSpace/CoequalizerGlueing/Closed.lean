/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Countable.Small
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Coproduct
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.KernelPairCoequalizer
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IsoOverOpen

/-!
# Closed-coproduct kernel-pair coequalizers

For a proper morphism that is an isomorphism over the complement of a closed
immersion, the kernel-pair quotient of the coproduct with the closed subspace
is a finite universal homeomorphism, is unchanged over the complement, and
receives the canonical lift of the closed subspace.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.CoequalizerGlueing

variable {S : Scheme.{u}} {X X' Z : AlgebraicSpace S}

/-- The two-element family whose coproduct is `X' ⨿ Z`. -/
def closedFamily (f : X' ⟶ X) (i : Z ⟶ X) (b : Bool) : AlgebraicSpace S :=
  match b with
  | false => X'
  | true => Z

/-- The `false` summand of the closed coproduct family is `X'`. -/
theorem closedFamily_false (f : X' ⟶ X) (i : Z ⟶ X) :
    closedFamily f i false = X' :=
  rfl

/-- The `true` summand of the closed coproduct family is `Z`. -/
theorem closedFamily_true (f : X' ⟶ X) (i : Z ⟶ X) :
    closedFamily f i true = Z :=
  rfl

end AlgebraicGeometry.AlgebraicSpace.CoequalizerGlueing
