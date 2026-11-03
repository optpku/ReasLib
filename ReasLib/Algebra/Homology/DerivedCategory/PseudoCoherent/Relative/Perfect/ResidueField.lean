/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Relative.Perfect
public import ReasLib.Algebra.Homology.DerivedCategory.ResidueField.PrimeFreeModel
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension
public import ReasLib.Algebra.Homology.DerivedCategory.TorAmplitude.Relative
import Mathlib.Tactic.CrossRefAttribute

/-!
# Relative perfectness from residue-field fibers

This leaf owns the local Tor-amplitude estimate and the global fiberwise criterion for relative
perfectness over a flat finitely presented algebra.

@stack 0DJH
@stack 0GHJ
-/

@[expose] public section

noncomputable section

open CategoryTheory
open CategoryTheory.Limits
open IsLocalRing

universe u

namespace CategoryTheory.DerivedCategory

/- Proof strategy: pass to the local rings `R_p → A_q`, use the chosen `d`-variable polynomial
presentation and the prime free-model comparison to convert residue-field homology vanishing into
the regular closed-fiber Tor-amplitude estimate, then transport the resulting interval along
localization and the scalar-tower restriction comparison back to `R`. -/

/- Proof strategy: in the forward direction use finite Tor dimension after restriction and scalar
extension to every residue field.  Conversely, localize at each prime, choose a finite polynomial
presentation, apply
`localized_hasTorAmplitudeIn_over_base_of_pseudoCoherent_of_baseResidueFieldHomology_vanishing`,
and combine the resulting local lower bounds with pseudo-coherence and local detection of finite
Tor dimension; finish with `isPerfectOver_iff`. -/

end CategoryTheory.DerivedCategory
