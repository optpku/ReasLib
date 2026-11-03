/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DirectLimit.Algebra.Approximation.Essential
public import ReasLib.RingTheory.DirectLimit.Algebra.Approximation.Local
public import ReasLib.RingTheory.DirectLimit.Algebra.Approximation.Tail.Core
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Approximation properties on cofinal tails

This leaf transports optional property layers of a directed approximation to
any cofinal tail.  The resulting facts are canonical instances, so consumers
can apply locality and essential-finiteness APIs to a tail without rebuilding
the corresponding stagewise bundles.
-/

@[expose] public section

universe u v

namespace Ring.DirectLimit.Algebra.Approximation.Hom

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
variable {f : R →+* S}

end Ring.DirectLimit.Algebra.Approximation.Hom
