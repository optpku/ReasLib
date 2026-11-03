/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GeneralLinear.Two
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Line.Immersion
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry

universe u

variable (k : Type u) [Field k]

/- Example 26.21.17 (1): `GL₂,k` and its first-row morphism to the punctured affine plane are
explicit objects indexed by matrix positions. -/
@[stacks 01KX] #check GLTwo.coordinateRing k

@[stacks 01KX] #check GLTwo.scheme k
#synth IsAffine (GLTwo.scheme k)
@[stacks 01KX] #check GLTwo.toAffinePlaneComap k

@[stacks 01KX] #check GLTwo.toAffinePlane k

@[stacks 01KX "punctured-plane affine/polynomial-spectrum comparison"]
#check PuncturedAffineSpace.coordinateModelIso (ULift.{u} (Fin 2)) k

/- Example 26.21.17 (2): the image is not contained in any affine open of the punctured affine
plane. -/

/- Example 26.21.17 (3): projectivizing the first row gives a canonical surjection from `GL₂,k`
onto the projective line. -/

/- Example 26.21.17 (4): the projective line has no immersion into an affine scheme. -/

