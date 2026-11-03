/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.CategoryTheory.Whiskering
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Noetherian
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CoherentFormalModule.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.IdealPower.Quotient

/-!
# Internal kernels of coherent formal modules
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace CoherentFormalModules

variable {S : Scheme.{u}} {X : AlgebraicSpace S} 

namespace Kernel

section LimitLift

end LimitLift

end Kernel

end CoherentFormalModules

end AlgebraicGeometry.AlgebraicSpace
