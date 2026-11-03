/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.InternalHom
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.StructureModule
public import Mathlib.LinearAlgebra.Span.Basic

/-! # Scalar multiplication of local module morphisms -/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry
open CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules.InternalHom

variable {S : Scheme.{u}} {X : AlgebraicSpace S} 

end AlgebraicGeometry.AlgebraicSpace.Modules.InternalHom
