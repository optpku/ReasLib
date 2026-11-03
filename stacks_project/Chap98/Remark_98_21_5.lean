/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Deformation.SquareZero
import StacksCheckRecall

/-!
# Short exact sequences of square-zero thickenings

A short exact sequence of deformation situations over a fixed commutative
ring `A` is recorded by exactness of the induced sequence of square-zero
kernels, which forces the first thickening to be the trivial square-zero
extension `TrivSqZeroExt A I1`.
-/

@[expose] public section

open AlgebraicGeometry.Deformation

/- Remark 98.21.5 (1): a short exact sequence of deformation situations
`(x, A1' → A) → (x, A2' → A) → (x, A3' → A)` over a fixed object `x` of a
category fibred in groupoids over `(Sch/S)_fppf` means that the induced maps
of square-zero kernels `I_i = Ker(A_i' → A)` give a short exact sequence
`0 → I3 → I2 → I1 → 0` of `A`-modules. Lean records this as
`IsShortExact f21 f32` on morphisms `f21 : Hom π2 π1` and `f32 : Hom π3 π2`
of square-zero extensions of `A`. -/

/- Remark 98.21.5 (2): in a short exact sequence of deformation situations,
the composite `A3' → A1'` factors through `A`, so there is a canonical
isomorphism `A1' ≃+* TrivSqZeroExt A (kernelModule π1)` identifying `A1'`
with the trivial square-zero extension `A[I1]`. -/

