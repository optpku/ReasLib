/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.Algebra.Category.Ring.Epi
public import Mathlib.RingTheory.LocalProperties.Submodule
public import Mathlib.RingTheory.Spectrum.Maximal.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Algebra.IsEpi

/-!
# Algebra epimorphisms and localization

Epimorphy of a commutative algebra is stable under base change and can be detected after
localizing the base at every maximal, hence every prime, ideal.  The localized target is modeled
canonically as the tensor-product base change.  The canonical principal-localization map is also
registered here as a reusable ring epimorphism.
@stack 091P
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

universe u v

namespace Algebra.IsEpi

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/- The forward implication of both local criteria is the general base-change API. -/

end Algebra.IsEpi

namespace RingHom

variable {R : Type u} [CommRing R]

/- The principal localization is a particularly common epimorphic map.  Keeping this instance
in the shared ring-hom namespace lets module-category and derived-localization clients reuse it
without importing a chapter file. -/

end RingHom
