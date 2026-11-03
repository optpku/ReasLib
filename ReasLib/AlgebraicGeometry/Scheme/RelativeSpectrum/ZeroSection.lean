/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.Symmetric.Lift
public import ReasLib.AlgebraicGeometry.Scheme.RelativeSpectrum.Construction

/-!
# Zero sections of relative spectra

This file characterizes the zero section of a chosen relative-spectrum model
of the symmetric algebra of a quasicoherent module.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.RelativeSpectrumOver

variable {S : Scheme.{u}} {M : S.Modules} [M.IsQuasicoherent]

end AlgebraicGeometry.Scheme.RelativeSpectrumOver
