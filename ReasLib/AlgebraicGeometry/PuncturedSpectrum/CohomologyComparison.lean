/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Completion.FormalFunctions
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.IdealPower.Quotient
public import ReasLib.Topology.Sheaf.Cohomology.SupportedRestriction
public import ReasLib.AlgebraicGeometry.PuncturedSpectrum

/-!
# Cohomology comparisons on punctured spectra

Cohomology on an open containing the ideal support maps to the inverse limit of
ideal-power quotient cohomology. A separate construction retains cohomology of
ordinary direct images of restrictions, with the positive quotient tower.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open SheafOfModules.RingedSite.IdealSheaf
open SheafOfModules.RingedSite.IdealSheaf.PowerQuotientModule

noncomputable section

universe u

namespace AlgebraicGeometry.PuncturedSpectrum

open Scheme Scheme.ModuleDerived.DerivedCompletion

variable {A : Type u} [CommRing A] [IsLocalRing A]

end AlgebraicGeometry.PuncturedSpectrum
