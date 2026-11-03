/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Smooth.Basic
public import ReasLib.RingTheory.Ideal.LocallyNilpotent
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Smooth lifting across locally nilpotent ideals

This leaf owns the AlgHom-level lifting statement.  The neighboring
`RingHom.QuotientLift.Smooth` leaf owns packaged quotient-lift data; that
`Nonempty` package is intentionally not used as the public interface here,
because the lifting theorem has a prescribed source map as input.
-/

universe u v w

namespace Algebra.Smooth

variable {R : Type u} {S : Type v} {A : Type w}
variable [CommRing R] [CommRing S] [CommRing A]
variable [Algebra R S] [Algebra R A] [Smooth R S]

end Algebra.Smooth
