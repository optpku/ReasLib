/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AffinePlane.BlowupInverseImage
import StacksCheckRecall

/-!
# Inverse images under the origin blowup of the affine plane

The scheme-theoretic inverse image of `V(X 0 ^ 3, X 0 ^ 2 * X 1, X 0 * X 1 ^ 2, X 1 ^ 3)`
under the blowup of `A²_k` at the origin is an effective Cartier divisor, while an
explicit intermediate ideal provides a counterexample.
-/

@[expose] public section

universe u

open AlgebraicGeometry
open scoped AlgebraicGeometry

/- Exercise 111.61.5: the cubic monomial ideal has Cartier inverse image under
the origin blowup of the affine plane. -/

/- Exercise 111.61.5: the intermediate ideal gives a non-Cartier inverse image. -/

#check (AlgebraicGeometry.AffinePlaneBlowup.cubicIdeal :
  ∀ (k : Type u) [Field k], Ideal (AlgebraicGeometry.AffinePlaneBlowup.coordinateRing k))

#check (AlgebraicGeometry.AffinePlaneBlowup.cubicIdealSheaf :
  ∀ (k : Type u) [Field k],
    (AlgebraicGeometry.AffinePlaneBlowup.affinePlane k).IdealSheafData)
#check (AlgebraicGeometry.AffinePlaneBlowup.nonCartierIdeal :
  ∀ (k : Type u) [Field k], Ideal (AlgebraicGeometry.AffinePlaneBlowup.coordinateRing k))

#check (AlgebraicGeometry.AffinePlaneBlowup.nonCartierIdealSheaf :
  ∀ (k : Type u) [Field k],
    (AlgebraicGeometry.AffinePlaneBlowup.affinePlane k).IdealSheafData)
