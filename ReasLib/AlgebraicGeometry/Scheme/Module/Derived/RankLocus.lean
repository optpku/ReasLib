/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Annihilator
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback.Composition
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.FiberBetti
public import ReasLib.AlgebraicGeometry.Scheme.Module.FittingIdeal.Locus.Flat

@[expose] public section

/-!
# Rank loci of derived modules

This module constructs the degreewise rank locus of a derived module and records its
geometric and base-change properties at the lower endpoint of a Tor-amplitude interval.
-/

open AlgebraicGeometry CategoryTheory
open RingedSpace.ModuleDerived.Cohomology

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived

variable {X : Scheme.{u}}

/-- The rank-`r` locus of degree-`a` cohomology is the corresponding Fitting rank locus. -/
def rankLocus (E : RingedSpace.ModuleDerived X.toRingedSpace) (a : ℤ) (r : ℕ) :
    Scheme.{u} :=
  Scheme.fittingRankLocus (RingedSpace.ModuleDerived.cohomologySheaf E a) r

/-- The canonical morphism from a derived rank locus to its ambient scheme. -/
def rankLocusι (E : RingedSpace.ModuleDerived X.toRingedSpace) (a : ℤ) (r : ℕ) :
    rankLocus E a r ⟶ X :=
  Scheme.fittingRankLocusι (RingedSpace.ModuleDerived.cohomologySheaf E a) r

end AlgebraicGeometry.Scheme.ModuleDerived
