/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ComplexChart.Modification.EtaFlattening
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Cohomology.RankProfile

/-!
# Imports for cohomology rank profiles after eta flattening

This module re-exports the eta-flattening imports for divisor-chart modifications together
with the rank-profile imports for perfect complexes. The latter concern the ranks of
cohomology stalks on the locus where those stalks are finite free.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory RingedSpace.ModuleDerived

open RingedSpace.ModuleDerived.Cohomology
open RingedSpace.IdealSheaf.Eta.Derived
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.IsGoodTripleModification

end AlgebraicGeometry.Scheme.IsGoodTripleModification
