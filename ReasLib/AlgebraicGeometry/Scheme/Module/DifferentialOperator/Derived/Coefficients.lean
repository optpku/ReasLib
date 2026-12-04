/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham.Map
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Complex.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pullback.Complex
public import ReasLib.AlgebraicGeometry.Scheme.Module.DifferentialOperator.FiniteOrder

/-!
# Coefficients for complexes with differential operators

This module re-exports the category of quasicoherent modules with finite-order
relative differential operators as morphisms. Its imports also provide the
coefficient maps for relative de Rham complexes in commutative squares, pullback
of complexes on ringed sites, and the derived categories of ringed-site modules.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.FiniteOrderDifferentialOperatorCat

variable {X S : Scheme.{u}} (a : X ⟶ S)

end AlgebraicGeometry.Scheme.Hom.FiniteOrderDifferentialOperatorCat

namespace AlgebraicGeometry.Scheme.Modules.Kunneth

end AlgebraicGeometry.Scheme.Modules.Kunneth

end
