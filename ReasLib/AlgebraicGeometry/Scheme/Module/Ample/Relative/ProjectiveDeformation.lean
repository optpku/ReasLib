/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.InvertiblePower.Graded
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.HigherDirectImage
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TensorPower.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.Relative
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.FinitePresentation

/-!
# Imports for projective deformations

This module reexports the theory of flat and proper morphisms, thickenings, and morphisms of
finite presentation. It also exports relative ampleness, graded powers of invertible sheaves,
higher direct images, and results on finite presentation and base change for relative Proj.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry

noncomputable section

namespace AlgebraicGeometry.ProjectiveDeformation

open Scheme.Modules.Invertible

universe u

namespace Presentation

namespace BaseChange

end BaseChange

end Presentation

end AlgebraicGeometry.ProjectiveDeformation
