/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TensorUnit
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.Module.ZeroScheme.TensorSplitting.FirstProjection
public import ReasLib.AlgebraicGeometry.Scheme.Module.ZeroScheme.TensorSplitting.Over
public import ReasLib.AlgebraicGeometry.Scheme.UniversallyCatenary
public import ReasLib.Topology.Specialization.Dimension

/-!
# Unit-factor tensor-section splittings

This file records the normalization of a section as a tensor product with the
monoidal unit, its behavior under pullback, and the resulting geometric
splitting constructions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.TensorSectionSplitting

variable {Y : Scheme.{u}} {L : Y.Modules} 

variable {S : Scheme.{u}} (X : Over S)
variable (L : X.left.Modules) 

end AlgebraicGeometry.Scheme.TensorSectionSplitting

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme.TensorSectionSplitting

end AlgebraicGeometry.Scheme.TensorSectionSplitting
