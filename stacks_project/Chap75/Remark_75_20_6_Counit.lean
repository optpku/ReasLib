/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Monoidal.Adjunction.InternalHom
public import ReasLib.CategoryTheory.Monoidal.Functor.TensorComparison
public import stacks_project.Chap75.Lemma_75_20_4_BaseChange

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.BaseChange.InternalHom.Counit

/-! # Compatibility checks for derived internal Hom and the counit square -/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory
open AlgebraicGeometry.AlgebraicSpace.Hom
open CategoryTheory.Limits CategoryTheory.MonoidalClosed
open CategoryTheory.DerivedCategory CategoryTheory.Functor

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

end AlgebraicGeometry.AlgebraicSpace.Modules

namespace AlgebraicGeometry.AlgebraicSpace.Hom.DerivedBaseChange.InternalHom

variable {S : Scheme.{u}} {X' X Y' Y : AlgebraicSpace S}
variable (g' : X' ⟶ X) {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}

end AlgebraicGeometry.AlgebraicSpace.Hom.DerivedBaseChange.InternalHom

namespace AlgebraicGeometry.AlgebraicSpace.TorIndependentBaseChange.InternalHom

end AlgebraicGeometry.AlgebraicSpace.TorIndependentBaseChange.InternalHom
