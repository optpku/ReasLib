/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.Ind
public import ReasLib.CategoryTheory.Presentation.Finite
public import ReasLib.CategoryTheory.Sites.SheafifiedRepresentable
import ReasLib.CategoryTheory.Sites.SheafifiedRepresentable.Cover
public import ReasLib.CategoryTheory.Sites.QuasiCompact.Basis
import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite presentations from a quasi-compact basis

Sheafified representables attached to a quasi-compact basis generate all set-valued sheaves under
filtered colimits of finite coequalizer presentations.
-/

@[expose] public section

universe u v

namespace CategoryTheory.GrothendieckTopology.Basis

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (B : Set C)
variable [HasWeakSheafify J (Type (max u v))]

/-- Equation 18.30.7.1: the property of admitting a finite coequalizer presentation by
sheafified representables attached to objects of `B`. -/
@[stacks 09Y7]
abbrev finiteSheafPresentation : ObjectProperty (Sheaf J (Type (max u v))) :=
  J.sheafifiedRepresentableFunctor.finiteCoequalizerPresentation B

end CategoryTheory.GrothendieckTopology.Basis

namespace CategoryTheory.Coverage.Basis

variable {C : Type u} [Category.{v} C] (K : Coverage C) (B : Set C)
variable [HasWeakSheafify K.toGrothendieck (Type (max u v))]

end CategoryTheory.Coverage.Basis
