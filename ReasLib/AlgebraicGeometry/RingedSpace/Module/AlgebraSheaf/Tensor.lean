/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.TensorAlgebra
public import ReasLib.Algebra.Category.ModuleCat.TensorAlgebra.Multiplication
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Sheafification
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Sheafification.Tensor
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SheafificationMonoidal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Site
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Tensor-algebra sheaves on ringed spaces

The ringed-space API is a thin specialization of the tensor-algebra functor on an arbitrary
commutative ringed site.  The reusable sectionwise restriction maps, functoriality, and
degree-one inclusion are owned below the geometric layer.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.TensorAlg

variable {X : RingedSpace.{u}}

/-- The tensor algebra of the module of sections over an open set. -/
abbrev obj (F : X.Modules) (U : (TopologicalSpace.Opens X)ᵒᵖ) :
    ModuleCat (X.presheaf.obj U) :=
  PresheafOfModules.TensorAlgebra.obj X.presheaf F.val U

end AlgebraicGeometry.RingedSpace.TensorAlg

/- Textbook notation for the tensor-algebra module sheaf. -/

