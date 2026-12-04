/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham.LogPole.ResidueSequence
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.CanonicalAction
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.FirstChern
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedImmersion.Pushforward
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Pullback
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Homotopy.Exact
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact

/-!
# Imports for the log pole boundary map

This module collects the logarithmic residue sequence and direct image along a
closed immersion. It also reexports first Chern class and Picard pullback
interfaces, together with exact sequence constructions in the derived category.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape
open AlgebraicGeometry RingedSite.Hom
open RingedSpace.DeRham.LogPole

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham.LogPole

-- Local instance justification (defeq pin): localization and quotient terms must use the canonical derived category of the coefficient-module presentation used by the de Rham constructions.

-- Local instance justification (defeq pin): the restriction comparison uses the same specified coefficient pushforward and total-right-derived unit as CanonicalTensor.pushforward.

end AlgebraicGeometry.Scheme.DeRham.LogPole
