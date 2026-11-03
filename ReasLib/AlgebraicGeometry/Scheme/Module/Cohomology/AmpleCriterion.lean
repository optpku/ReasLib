/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.AffineCriterion
public import ReasLib.AlgebraicGeometry.Scheme.Module.TensorPower
public import ReasLib.AlgebraicGeometry.Scheme.QuasiAffine.Ample
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cohomology

/-!
# Cohomological criteria involving ample invertible modules

This file gives criteria for ampleness and affineness in terms of cohomology and tensor powers
of invertible modules.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

section

variable [CompactSpace X.carrier]

end

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.IsQuasiAffine

variable {X : Scheme.{u}}

end AlgebraicGeometry.Scheme.IsQuasiAffine
