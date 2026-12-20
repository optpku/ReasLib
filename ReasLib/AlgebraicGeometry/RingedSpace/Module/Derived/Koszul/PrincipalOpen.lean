/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import ReasLib.Algebra.Homology.Koszul.PowerTower
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Derived
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Basic
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import ReasLib.AlgebraicGeometry.Scheme.PrincipalOpen.Cech.Product
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact
public import ReasLib.CategoryTheory.InverseSystem.Sequential

/-!
# Powered Koszul comparisons on principal opens

This module constructs the canonical maps from sheafified powered Koszul ideal complexes to the
affine structure sheaf and the induced colimit comparison with degree-zero hypercohomology on a
finite union of principal opens.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open KoszulComplex.PowerTower

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.Koszul

variable {X : RingedSpace.{u}}

/-- The direct system of additive groups `Hom(Iₑ, E)` associated to an inverse
system `I`. -/
abbrev homDiagram (I : SequentialInverseSystem (ModuleDerived X)) (E : ModuleDerived X) :
    (ℕᵒᵖ)ᵒᵖ ⥤ AddCommGrpCat.{u + 1} :=
  I.op ⋙ preadditiveYoneda.obj E

end AlgebraicGeometry.RingedSpace.ModuleDerived.Koszul

end
