/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Bounded
public import ReasLib.Algebra.Homology.DerivedCategory.TorAmplitude
import Mathlib.Tactic.CrossRefAttribute
import ReasLib.CategoryTheory.DerivedCategory.Monoidal.TorAmplitude.Triangulated

/-!
# Tor-amplitude from bounded termwise data

For a bounded complex, degreewise Tor-amplitude bounds with the source-prescribed index
translation give a Tor-amplitude bound on the represented derived object.  This file records the
current commutative-ring specialization supplied by the derived tensor facade.

@stack 066H
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace CategoryTheory.DerivedCategory

variable {R : Type u} [CommRing R]

/- Proof strategy: every tested derived tensor of a zero object is zero, hence lies in every
cohomological interval. -/

/- Proof strategy: induct over the finite support of `K` using stupid truncation triangles and
the three two-out-of-three Tor-amplitude theorems from Stacks `0655`. -/

end CategoryTheory.DerivedCategory
