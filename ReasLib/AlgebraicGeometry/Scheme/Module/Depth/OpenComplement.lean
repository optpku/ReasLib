/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedPoints.Depth
public import ReasLib.AlgebraicGeometry.Scheme.Module.WeaklyAssociatedPoints.Pushforward
public import ReasLib.AlgebraicGeometry.Scheme.Module.WeaklyAssociatedPoints.Support
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections.Open

/-!
# Depth and extension across an open complement

This file relates depth conditions away from an open subset to extension of coherent scheme
modules and their global sections.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open scoped AlgebraicGeometry ENat

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [IsLocallyNoetherian X]
variable (U : X.Opens) (ℱ : X.Modules) [ℱ.IsCoherent]

end AlgebraicGeometry.Scheme.Modules
