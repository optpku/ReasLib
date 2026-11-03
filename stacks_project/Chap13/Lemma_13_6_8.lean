/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.CategoryTheory.ObjectProperty.Localization.Triangulated.VerdierQuotient.Factorization
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 13.6.8

The reusable content of the proof is owned by `ReasLib`: vanishing on an
object property implies inversion of its Verdier morphisms, and homological or
exact structure descends through an arbitrary triangulated localization.  This
file retains the source-facing strict existence-and-uniqueness formulation.
-/

/- Lemma 13.6.8 (1): a homological functor vanishing on `P` admits a unique
strict homological factorization through the Verdier quotient. -/

/- The reusable homological API exposes the canonical factor, its comparison,
homologicality, and its action on morphisms from the quotient functor. -/
#check @CategoryTheory.ObjectProperty.VerdierQuotient.Homological.factor
#check @CategoryTheory.ObjectProperty.VerdierQuotient.Homological.factor.facIso

/- Lemma 13.6.8 (2): an exact functor vanishing on `P` admits a unique strict
factorization through the Verdier quotient with triangulated structure. -/

/- The reusable exact API additionally installs the canonical shift comparison
and triangulated-functor instance on the factor. -/
#check @CategoryTheory.ObjectProperty.VerdierQuotient.Exact.factor
#check @CategoryTheory.ObjectProperty.VerdierQuotient.Exact.factor.facIso
#check @CategoryTheory.ObjectProperty.VerdierQuotient.Exact.factor.commShift

