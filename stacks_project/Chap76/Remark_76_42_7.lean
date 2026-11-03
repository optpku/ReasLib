/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CoherentFormalModule.MapAnnihilation
import StacksCheckRecall

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.CoherentFormalMap

noncomputable section

universe u

/- Remark 76.42.7: for a morphism of coherent formal modules on a Noetherian algebraic
space, uniform annihilation of all positive-stage kernels and cokernels, annihilation of
the corresponding completed maps on every affine étale chart, and annihilation on some
surjective affine étale chart are equivalent. When this holds, α is a map whose kernel
and cokernel are annihilated by a power of K. -/

