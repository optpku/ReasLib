/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.RingHom.Local.AtPrime

@[expose] public section

/-!
# Finite Presentation Near a Prime

This leaf gives the algebra-side form of the principal-open finite-presentation
condition owned generically by `RingHom.FinitePresentationAt`.  It is kept
separate from the ring-hom leaf because statements about `Algebra.SmoothAtPrime`
naturally use the ambient algebra form.

@stack 00TF
-/

universe u v

namespace Algebra

variable (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]

/-- The `R`-algebra `S` is of finite presentation near `q` when it is of finite
presentation after inverting one element outside `q`. -/
@[stacks 00TF "finite presentation near a prime"]
def FinitePresentationAt (q : PrimeSpectrum S) : Prop :=
  (algebraMap R S).FinitePresentationAt q

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

namespace FinitePresentationAt

end FinitePresentationAt

end Algebra
