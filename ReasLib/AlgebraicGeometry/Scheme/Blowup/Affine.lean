/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.Rees
public import ReasLib.RingTheory.ReesAlgebra.BlowupChart

/-!
# Affine charts of blowups

This file identifies the inverse image of an affine open under a chosen blowup with the
projective spectrum of its Rees algebra and records the resulting affine blowup-chart cover.
-/

@[expose] public section

namespace AlgebraicGeometry

universe u

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

variable {X : Scheme.{u}} {I : X.IdealSheafData}

namespace Blowup

end Blowup

end

end AlgebraicGeometry
