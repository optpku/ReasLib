/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure.Finiteness
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Union
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Coherent

/-!
# Reduced point closures and coherent modules

This module re-exports local Noetherianity of reduced point closures in locally
Noetherian schemes and quasi-compactness of their inclusions. It also collects
the structure-sheaf pushforwards used for scheme-theoretic unions of closed
subschemes and the category of coherent modules on a ringed space.
-/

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
