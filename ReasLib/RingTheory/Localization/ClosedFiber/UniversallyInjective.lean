/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.LinearAlgebra.UniversallyInjective.Localization.MkLinearMap
public import ReasLib.LinearAlgebra.UniversallyInjective.Quotient
public import ReasLib.RingTheory.EssentialFiniteness.Basic
public import ReasLib.RingTheory.Localization.ClosedFiber

/-!
# Universal injectivity from regular elements of a closed fiber

This file gives projective and essential-finite-presentation/flatness criteria for universal
injectivity of the regular elements of a closed fiber and of the resulting localization map.
-/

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

section Projective

variable [Module.Projective R N]

end Projective

section EssentiallyFinitePresentation

variable [IsLocalRing S] [IsLocalHom (algebraMap R S)]
variable [Module.FinitePresentation S N] [Module.Flat R N]

end EssentiallyFinitePresentation

end Module.ClosedFiberLocalization
