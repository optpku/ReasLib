/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.RingTheory.Localization.Away.Iterated

/-!
# Canonical Equivalence for Iterated Principal Localizations

This leaf identifies the localization of `Localization.Away a` away from the
image of `b` with `Localization.Away (a * b)`.  The target uses the named
right-handed algebra action from `Localization.Away.Iterated.rightAlgebra`.

@stack 051T
-/

@[expose] public section

universe u v

noncomputable section

namespace Localization.Away.Iterated

variable {R : Type u} [CommSemiring R]

end Localization.Away.Iterated

namespace Localization.Away

variable {R : Type u} [CommSemiring R]

/-- Reindex a principal localization algebra along an equality of its
distinguished denominators. -/
@[stacks 051T "principal-localization denominator algebra equivalence"]
noncomputable def denominatorEquiv {a b : R} (h : a = b) :
    Localization.Away a ≃ₐ[R] Localization.Away b :=
  h.rec (AlgEquiv.refl)

variable {S : Type v} [CommSemiring S]

/-- The canonical map on product principal localizations induced by a ring
homomorphism.  Its codomain is indexed by `φ a * φ b`, the denominator shape
used by pairwise gluing overlaps. -/
@[stacks 05EQ "product principal-localization base-change map"]
noncomputable def productMap (φ : R →+* S) (a b : R) :
    Localization.Away (a * b) →+* Localization.Away (φ a * φ b) :=
  (denominatorEquiv (map_mul φ a b)).toRingHom.comp
    (Localization.awayMap φ (a * b))

end Localization.Away
