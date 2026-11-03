/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.SerreCriterion
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Pullback

/-!
# Ampleness and finite morphisms

This file relates ampleness of an invertible scheme module to ampleness of its pullback along a
finite surjective morphism between schemes proper over a Noetherian affine base.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}}

end AlgebraicGeometry.Scheme.Modules
