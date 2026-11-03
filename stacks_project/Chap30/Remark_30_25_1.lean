/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.MapAnnihilation

open CategoryTheory Opposite AlgebraicGeometry

noncomputable section

universe u

/- Remark 30.25.1: for a morphism of coherent formal modules, uniform annihilation of all
positive-stage kernels and cokernels, affine-local annihilation of the corresponding completed
maps, and annihilation on a finite affine open cover are equivalent. -/

