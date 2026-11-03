/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.AdicCompletion.Henselian
public import ReasLib.RingTheory.AdicCompletion.LocalMap
public import ReasLib.RingTheory.Henselian.Henselization
public import ReasLib.RingTheory.Regular.GRing
public import ReasLib.RingTheory.Regular.RingMap
public import ReasLib.RingTheory.RingHom.IndEtale.Henselian

@[expose] public section

/-!
# Henselizations inside adic completions

@stack 06LJ
@stack 0A1W

For a Noetherian local ring, the structural map to a henselization induces a
bijective map on maximal-ideal completions.  A comparison map from the
henselization to the base completion is characterized by becoming the
structural map after passage to the henselization completion.  This
characterization avoids choosing computational data from a bijectivity proof.
Domain and regularity hypotheses enter only when identifying its range.
-/

open IsLocalRing

universe u v

namespace IsHenselizationOf.Completion

variable {R : Type u} [CommRing R] [IsLocalRing R]
variable {Rh : Type v} [CommRing Rh] [Algebra R Rh] [IsHenselizationOf R Rh]

namespace Comparison

end Comparison

namespace IsComparison

variable {iota jota : Rh →ₐ[R] AdicCompletion (maximalIdeal R) R}

end IsComparison

namespace Comparison

end Comparison

end IsHenselizationOf.Completion
