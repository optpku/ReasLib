/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.InvertiblePower.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Spec
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject
public import ReasLib.AlgebraicGeometry.Scheme.Module.TensorPower
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Action
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Quotient.Module
public import Mathlib.CategoryTheory.Subobject.FactorThru

/-!
# Scheme module imports for Cartier twists

This module reexports ideal sheaves on affine spectra, their subobject
description, and the action and quotient constructions for ideal sheaves. It
also brings together the tensor-power interface for invertible scheme modules
and comparison maps for invertible powers on ringed spaces.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open SheafOfModules.RingedSite.IdealSheaf

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.CartierTwist

variable {X : Scheme.{u}} (J : X.IdealSheafData) 

end AlgebraicGeometry.Scheme.Modules.CartierTwist
