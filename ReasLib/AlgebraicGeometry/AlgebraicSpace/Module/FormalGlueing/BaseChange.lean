/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FormalGlueing.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.FormalGlueing
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FormalGlueing

/-! # Base change of reverse formal-glueing kernels -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.FormalGlueing
open AlgebraicGeometry.AlgebraicSpace.Modules

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules.FormalGlueing

section

variable {S : Scheme.{u}} {X Y Z X' : AlgebraicSpace S}
variable (f : Y ⟶ X) (i : Z ⟶ X) (g : X' ⟶ X) [IsClosedImmersion i]

end

section

variable {S : Scheme.{u}} {X Y Z X' : AlgebraicSpace S}
variable (f : Y ⟶ X) (i : Z ⟶ X) (g : X' ⟶ X) [IsClosedImmersion i]

end

end AlgebraicGeometry.AlgebraicSpace.Modules.FormalGlueing

namespace AlgebraicGeometry.AlgebraicSpace

open Modules.FormalGlueing

end AlgebraicGeometry.AlgebraicSpace
