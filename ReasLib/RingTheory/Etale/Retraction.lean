/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Faithfully flat étale retractions

A commutative ring has the faithfully flat étale retraction property when every
faithfully flat étale algebra over it admits an algebra retraction. This
property passes to quotient rings.
-/

@[expose] public section

universe u

namespace Algebra

/-- A commutative ring has the faithfully flat étale retraction property when
every faithfully flat étale algebra over it admits a retraction. -/
@[mk_iff]
class HasFaithfullyFlatEtaleRetraction (R : Type u) [CommRing R] : Prop where
  /-- Every faithfully flat étale algebra over `R` admits an `R`-algebra
  retraction. -/
  nonempty_retraction {S : Type u} [CommRing S] [Algebra R S] [Etale R S]
    [Module.FaithfullyFlat R S] : Nonempty (S →ₐ[R] R)

namespace HasFaithfullyFlatEtaleRetraction

variable {R : Type u} [CommRing R]

end HasFaithfullyFlatEtaleRetraction

end Algebra
