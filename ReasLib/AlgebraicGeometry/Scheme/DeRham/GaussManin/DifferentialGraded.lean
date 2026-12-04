/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.CupProduct
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Algebra
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DeRham

/-!
# Differential graded imports for the Gauss–Manin construction

This module re-exports de Rham complexes on ringed sites and sheaves of differential
graded algebras, whose differential satisfies the graded Leibniz rule. It also
brings in the wedge and cup product imports for relative de Rham cohomology.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory ComplexShape
open SheafOfModules SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham

end AlgebraicGeometry.Scheme.DeRham

