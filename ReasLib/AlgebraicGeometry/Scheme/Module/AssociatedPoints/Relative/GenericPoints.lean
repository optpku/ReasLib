/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure
public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedPoints.Relative

/-!
# Generic points and relative associated points

This module collects quasi-coherent sheaves and the fibrewise associated
point context for studying generic points. It re-exports the reduced scheme
structure on the closure of a point and the maps between such closures
induced by scheme morphisms.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.relativeAssassin

end AlgebraicGeometry.Scheme.Modules.relativeAssassin
