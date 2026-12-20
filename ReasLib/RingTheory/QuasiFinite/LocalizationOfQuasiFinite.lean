/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.QuasiFinite.Basic

/-!
# Localizations of quasi-finite algebras

`Algebra.IsLocalizationOfQuasiFinite R S` says that `R → S` factors through a
finite-type `R`-algebra `C` with finite fibers and that `S` is a localization of
`C` at a submonoid. The finite-type and finite-fiber conditions together give
quasi-finiteness in the sense of the [Stacks Project,
Quasi-finite maps](https://stacks.math.columbia.edu/tag/00PL).

`RingHom.IsLocalizationOfQuasiFinite` expresses the same condition for a ring
homomorphism via its associated algebra structure.
-/

@[expose] public section

universe u

namespace Algebra

/-- An algebra is a localization of a quasi-finite algebra in the Stacks sense: it is a
localization of a finite-type quasi-finite algebra over the same base. -/
def IsLocalizationOfQuasiFinite (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] : Prop :=
  ∃ (C : Type u) (_ : CommRing C) (_ : Algebra R C) (_ : Algebra C S)
      (_ : IsScalarTower R C S) (M : Submonoid C),
    FiniteType R C ∧ QuasiFinite R C ∧ IsLocalization M S

end Algebra

namespace RingHom

/-- A ring homomorphism is a localization of a quasi-finite ring map in the Stacks sense:
it factors as a finite-type quasi-finite algebra followed by a localization. -/
def IsLocalizationOfQuasiFinite {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) : Prop :=
  @Algebra.IsLocalizationOfQuasiFinite R S _ _ f.toAlgebra

end RingHom
