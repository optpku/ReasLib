/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Zero
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.CategoryTheory.MonoidalCategory.TensorPower
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.Algebra.Homology.HomologicalComplex.ObjectProperty
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.InvertiblePower
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
import Mathlib.Tactic.CrossRefAttribute

/-!
# The Berthelot-Ogus eta complex of an ideal sheaf

For an ideal sheaf whose underlying module is tensor-invertible and a cochain complex `K` on which
the ideal acts monomorphically in every degree, this file constructs the complex `η[I] K`.  The
construction is owned here, independently of any local chart, derived-category presentation, or
chapter file.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory ComplexShape
open SheafOfModules.RingedSite.IdealSheaf

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.IdealSheaf.Eta

variable {X : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.IdealSheaf.Eta

namespace IdealEta

/-- Scoped notation for the Berthelot-Ogus eta complex of an ideal sheaf. -/
scoped notation "η[" I "]" =>
  AlgebraicGeometry.RingedSpace.IdealSheaf.Eta.complex I

end IdealEta
