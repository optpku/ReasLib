/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve.FiniteBirational
import StacksCheckRecall

/-!
# Exercise 111.54.5

For a field `k` and a finite birational morphism `π : X ⟶ Y` of curves over `k`
with `X` projective and nonsingular, `Y` is proper, `π` is the normalization of
`Y`, and some dense open `V ⊆ Y` has `π.left ∣_ V` an isomorphism. The exercise
produces an ample effective Cartier divisor on the isomorphism open, pushes it
forward to `Y`, and compares global sections of the corresponding twists via the
cokernel of `𝒪_Y ⟶ π_* 𝒪_X`.

Over the affine spectrum of a field, projectivity of `X.hom` is equivalently
expressed by `IsProper X.hom` together with
`Scheme.Modules.HasAmpleInvertibleModule X.left`. The shared statements retain
both intrinsic hypotheses, as well as regularity and the finite birational map.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.IdealSheafData
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

noncomputable section

universe u

/- The finite birational projective-curve setup implies properness of the target. -/

/- The given morphism identifies the source with the actual normalization of the target. -/

/- Exercise 111.54.5 (1): an ample effective Cartier divisor exists inside the
full inverse image of the dense isomorphism open. -/

/- Exercise 111.54.5 (2): the scheme-theoretic image `D.map π.left` is an
effective Cartier divisor on the target. -/

/- Exercise 111.54.5 (3): the actual structure-module map has coherent cokernel. -/

/- Exercise 111.54.5 (4): the same cokernel is supported in the complement
of the dense isomorphism open. -/

/- Exercise 111.54.5 (5): every integral twist admits a monomorphism with
cokernel isomorphic to the fixed structure-module cokernel. -/

/- Exercise 111.54.5 (6): the signed global-section dimension difference is
nonnegative and bounded above by `dim_k H⁰(Y, Q)`. -/

/- Exercise 111.54.5 (7): ampleness on the source implies arbitrarily large
spaces of global sections on the target for all sufficiently large natural twists. -/

