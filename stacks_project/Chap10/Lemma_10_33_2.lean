/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import Mathlib.RingTheory.Localization.Away.Lemmas
public import Mathlib.RingTheory.TotallySplit
import StacksCheckRecall

/-!
@stack 02JI
-/

@[expose] public section

-- Declarations for this item will be appended below by the statement pipeline.

/-
Domain triage:
* primary domain: localization images on prime spectra and idempotent splittings of commutative
  rings;
* sampled owner declarations:
  `PrimeSpectrum.existsUnique_idempotent_basicOpen_eq_of_isClopen`,
  `algebraMap_surjective_of_isClosed_range_comap`,
  `IsLocalization.away_of_isIdempotentElem`,
  `AlgEquiv.prodQuotientOfIsIdempotentElem`;
* best owner abstraction: the image of `Spec(S⁻¹R) → Spec(R)` as a clopen/basic-open subset,
  classified by an idempotent and then converted to a canonical product decomposition;
* layer: `source-facing`, since Lemma 10.33.2 adds the textbook closed-image-to-product statement
  rather than merely recalling one owner theorem.

Primitive-vs-derived split:
* primitive data: the submonoid `S`, the closedness of the image of `Spec(S⁻¹R) → Spec(R)`, and
  the auxiliary hypothesis that `Spec(R)` is Noetherian or `S` is finitely generated;
* derived API: the unique idempotent cutting out that image, the induced `Away e` comparison, and
  the product decomposition `R ≃ Localization S × R/(e)`.
-/

universe u

open PrimeSpectrum TopologicalSpace

section

variable {R : Type u} [CommRing R]
variable (S : Submonoid R)

-- Local declaration justification (source-local notation): all three source-facing views use the
-- same localization image, and naming it keeps their hypotheses and conclusions readable.
local notation "imageSet" => Set.range (comap (algebraMap R (Localization S)))

end
