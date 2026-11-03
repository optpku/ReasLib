/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FormalGlueing.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent.FormalGlueing
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FormalGlueing

/-! # Base change of quasi-coherent formal-glueing triples -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.FormalGlueing
open CategoricalPullback

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.QCoh.FormalGlueing

section

variable {S : Scheme.{u}} {X Y Z X' : AlgebraicSpace S}
variable (f : Y ⟶ X) (i : Z ⟶ X) (g : X' ⟶ X) [IsClosedImmersion i]

end

namespace baseChange

end baseChange

section

variable {S : Scheme.{u}} {X Y Z X' : AlgebraicSpace S}
variable (f : Y ⟶ X) (i : Z ⟶ X) (g : X' ⟶ X) [IsClosedImmersion i]

end

end AlgebraicGeometry.AlgebraicSpace.QCoh.FormalGlueing

namespace AlgebraicGeometry.AlgebraicSpace

open QCoh.FormalGlueing

end AlgebraicGeometry.AlgebraicSpace
