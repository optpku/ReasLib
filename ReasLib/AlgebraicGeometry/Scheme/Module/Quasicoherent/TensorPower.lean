/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.TensorPower

/-!
# Integral tensor-power twists of quasicoherent modules

This file lifts tensoring by integral powers of an invertible scheme module to the
category of quasicoherent modules.
-/

@[expose] public section

open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.QCoh

variable {X : Scheme.{u}}

end AlgebraicGeometry.Scheme.QCoh
