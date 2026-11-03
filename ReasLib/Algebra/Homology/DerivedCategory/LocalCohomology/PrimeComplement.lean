/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.SubmonoidColimit

@[expose] public section

noncomputable section

universe u

open CategoryTheory Limits

namespace CategoryTheory.DerivedCategory.LocalCohomology

variable {A : Type u} [CommRing A]

/-- The support ideal obtained by adjoining the principal ideal of an element outside a prime ideal. -/
abbrev primeComplementSupport (I p : Ideal A) [p.IsPrime]
    (f : p.primeCompl.Divisibility) : Ideal A :=
  I ⊔ Ideal.span {(f : A)}

/-- The degree-`i` local-cohomology module supported on the zero locus of the support ideal associated to `f`. -/
noncomputable abbrev primeComplementStage (I : Ideal A) {p : Ideal A} [p.IsPrime]
    (M : ModuleCat A)
    (RΓ : (f : p.primeCompl.Divisibility) →
      DerivedCategory (ModuleCat A) ⥤ IdealPowerTorsion (primeComplementSupport I p f))
    (i : ℤ) (f : p.primeCompl.Divisibility) : ModuleCat A :=
  supportedCohomology (primeComplementSupport I p f) (RΓ f) M i

end CategoryTheory.DerivedCategory.LocalCohomology
