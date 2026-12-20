/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Localization.Algebra
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Maps between prime-complement localizations

The primitive localization map is owned by `IsLocalization.map`.  This leaf gives the
prime-complement specialization in a neutral namespace, together with its algebra-map and
surjectivity bridges.  The target is written using the mapped submonoid, so the construction does
not depend on a temporary `Algebra A B := f.toRingHom.toAlgebra` instance.
-/

@[expose] public section

universe u v w

namespace Localization.AtPrime

variable {A : Type u} {B : Type v}
variable [CommSemiring A] [CommSemiring B]

/-- Tag `087P`: the canonical ring map induced by `f` between prime-complement localizations. -/
@[stacks 087P "prime-complement localization map"]
noncomputable abbrev map (f : A →+* B) (p : Ideal A) [p.IsPrime] :
    Localization.AtPrime p →+*
      Localization (Submonoid.map f p.primeCompl) :=
  IsLocalization.map
    (Localization (Submonoid.map f p.primeCompl)) f p.primeCompl.le_comap_map

end Localization.AtPrime

namespace AlgHom.Localization.AtPrime

variable {R : Type u} {A : Type v} {B : Type w}
variable [CommSemiring R] [CommSemiring A] [CommSemiring B]
variable [Algebra R A] [Algebra R B]

end AlgHom.Localization.AtPrime
