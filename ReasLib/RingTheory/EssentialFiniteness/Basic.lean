/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Mathlib.RingTheory.RingHomProperties
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Essentially Finitely Presented Algebras

This module owns the algebra and ring-homomorphism predicates for essential
finite presentation, together with their direct finite-presentation and
localization interfaces.
-/

@[expose] public section

universe u v w uP

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

namespace Algebra

variable (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]

/-- An `R`-algebra `S` is essentially of finite presentation when it is the localization of a
finitely presented quotient of a finite-variable polynomial `R`-algebra. -/
@[stacks 00QM]
class EssFinitePresentation : Prop where
  cond :
    ∃ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) R)) (_ : I.FG)
      (_ : Algebra (MvPolynomial (Fin n) R ⧸ I) S)
      (_ : IsScalarTower R (MvPolynomial (Fin n) R ⧸ I) S)
      (M : Submonoid (MvPolynomial (Fin n) R ⧸ I)),
      IsLocalization M S

end Algebra

namespace RingHom

/-- A ring homomorphism whose target is a localization of a quotient of its source. -/
def IsLocalizationOfQuotient (f : R →+* S) : Prop :=
  ∃ (I : Ideal R) (_ : Algebra (R ⧸ I) S) (M : Submonoid (R ⧸ I))
    (_ : IsLocalization M S),
      f = (algebraMap (R ⧸ I) S).comp (Ideal.Quotient.mk I)

/-- A ring map is essentially of finite presentation when its induced source algebra has that
property. -/
@[stacks 00QM, algebraize Algebra.EssFinitePresentation]
def EssFinitePresentation (f : R →+* S) : Prop :=
  -- Local instance justification (noncanonical choice): The explicit ring map f selects the R-algebra structure on S used by this predicate.
  letI := f.toAlgebra
  Algebra.EssFinitePresentation R S

namespace EssFinitePresentation

end EssFinitePresentation

end RingHom
