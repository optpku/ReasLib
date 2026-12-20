/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Localization.Algebra
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Base change of algebra homomorphisms along localization

This leaf owns the algebra map obtained by localizing both sides of an
algebra homomorphism at a submonoid of the common base ring.
-/

universe u v w x

namespace AlgHom.Localization

variable {R : Type u} {A : Type v} {B : Type w} {C : Type x}
variable [CommRing R] [CommRing A] [CommRing B] [CommRing C]
variable [Algebra R A] [Algebra R B] [Algebra R C]

/-- The base change of an algebra homomorphism along localization at a
submonoid of its base ring. -/
@[stacks 07F4 "localization base change map"]
noncomputable abbrev baseChange (f : A →ₐ[R] B) (S : Submonoid R) :
    Localization (Algebra.algebraMapSubmonoid A S) →ₐ[Localization S]
      Localization (Algebra.algebraMapSubmonoid B S) :=
  IsLocalization.mapₐ S (Localization S)
    (Localization (Algebra.algebraMapSubmonoid A S))
    (Localization (Algebra.algebraMapSubmonoid B S)) f

end AlgHom.Localization
