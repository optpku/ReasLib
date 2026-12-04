/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham.LogPole.ResidueSequence
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.GaussManin.DifferentialGraded
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ExteriorPower.DegreeOne
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ExteriorPower.Multiplication
public import ReasLib.Algebra.Homology.Embedding.UpNatMonoidal

/-!
# Exterior multiplication for the logarithmic de Rham setup

This module re-exports the logarithmic residue sequence prerequisites and the
differential graded algebra framework for relative de Rham complexes. It also
provides access to the identification of the first exterior power with the original
module sheaf, multiplication of exterior powers, and the monoidal embedding of
nonnegatively graded cochain complexes into integer-graded complexes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory ComplexShape
open AlgebraicGeometry
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.DeRham.LogPole.Canonical

end AlgebraicGeometry.RingedSpace.DeRham.LogPole.Canonical
