/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.GradedAlgebra.Irrelevant.Dimension
public import ReasLib.RingTheory.GradedAlgebra.DegreeOne
public import ReasLib.RingTheory.Ideal.HilbertSamuel.Dimension
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Hilbert functions at the irrelevant closed point

The local Hilbert--Samuel function is first compared with the cardinal rank of
each homogeneous piece.  Finite-dimensional and polynomial formulations are
separate companions, so the core statement does not carry unnecessary
finite-type assumptions.
-/

open scoped HomogeneousIdeal
open IsLocalRing

universe u v

namespace HomogeneousIdeal.Irrelevant

variable {k : Type u} {S : Type v} [Field k] [CommRing S] [Algebra k S]
variable (𝒜 : ℕ → Submodule k S) [GradedAlgebra 𝒜]

end HomogeneousIdeal.Irrelevant
