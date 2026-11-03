/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure.Finiteness
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Union
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Coherent

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.PointClosure

variable {U X : Scheme.{u}}

section

variable [IsLocallyNoetherian U] [IsLocallyNoetherian X]
variable (j : U ⟶ X) [IsOpenImmersion j] (x : U)

end

end AlgebraicGeometry.Scheme.PointClosure
