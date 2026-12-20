/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Unramified.Basic
public import Mathlib.RingTheory.Unramified.Locus
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.RingHom.AtPrime
public import ReasLib.RingTheory.RingHom.Unramified

@[expose] public section

/-!
# G-Unramified Algebras

Mathlib's `Algebra.Unramified` models an unramified finite-type algebra.
This leaf adds the reusable finite-presentation refinement used by the Stacks
Project, together with its basic-open primewise formulations. The canonical
pointwise owner remains Mathlib's `Algebra.IsUnramifiedAt`.

@stack 00UT
@stack 00UU
-/

universe u v

namespace Algebra

variable (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]

/-- An `R`-algebra is G-unramified when it is unramified and finitely presented over `R`. -/
@[stacks 00UT]
class GUnramified : Prop extends Unramified R S, FinitePresentation R S

namespace GUnramified

/-- A formally unramified finitely presented algebra is G-unramified. -/
@[stacks 00UT "formally unramified finite presentations are G-unramified"]
instance instOfFormalFp
    [FormallyUnramified R S] [FinitePresentation R S] : Algebra.GUnramified R S where
  toUnramified := {}
  toFinitePresentation := inferInstance

end GUnramified

end Algebra

namespace RingHom

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

/-- A ring homomorphism is G-unramified when its induced algebra is
unramified and finitely presented. -/
@[stacks 00UT "G-unramified ring homomorphism", algebraize RingHom.GUnramified.toAlgebra]
def GUnramified (f : R →+* S) : Prop :=
  @Algebra.GUnramified R S _ _ f.toAlgebra

namespace GUnramified

end GUnramified

end RingHom

namespace Algebra

variable (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]

/-- An `R`-algebra is unramified at `q` when it is unramified on a principal open
neighborhood of `q`. -/
@[stacks 00UT]
def UnramifiedAt (q : PrimeSpectrum S) : Prop :=
  RingHom.AtPrime (fun f ↦ f.Unramified) (algebraMap R S) q

/-- An `R`-algebra is G-unramified at `q` when it is G-unramified on a principal open
neighborhood of `q`. -/
@[stacks 00UT]
def GUnramifiedAt (q : PrimeSpectrum S) : Prop :=
  RingHom.AtPrime (fun f ↦ f.GUnramified) (algebraMap R S) q

namespace UnramifiedAt

end UnramifiedAt

namespace GUnramifiedAt

end GUnramifiedAt

end Algebra
