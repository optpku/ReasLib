/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Localization.ClosedFiber.UniversallyInjective
import StacksCheckRecall

@[expose] public section

universe u v w z

namespace Module.ClosedFiberLocalization

variable {R : Type u} {S : Type v} {N : Type w}
variable [CommRing R] [CommRing S] [Algebra R S] [IsLocalRing R]
variable [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]
variable [IsNoetherianRing
  (S ⧸ Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R))]
variable [Module.Finite
  (S ⧸ Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R))
  (N ⧸ (Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R) •
    (⊤ : Submodule S N)))]
variable [Module.Projective R N]

/- Lemma 38.7.6 (1): every element acting regularly on the closed fiber of a
projective `R`-module `N` acts on `N` by a universally injective `R`-linear map. -/

/- Lemma 38.7.6 (2): the canonical map from a projective `R`-module `N` to
its localization at the elements acting regularly on its closed fiber is
universally injective over `R`. -/

end Module.ClosedFiberLocalization
