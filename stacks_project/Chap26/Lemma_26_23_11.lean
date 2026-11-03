/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.ProductSpectrum.SigmaSpec.FieldSpectra

@[expose] public section

open AlgebraicGeometry

/- Lemma 26.23.11 (1): every monomorphism into the spectrum of a finite product of fields is,
over the target, the inclusion of the factors indexed by a subset. -/

/- Lemma 26.23.11 (2): every monomorphism into an arbitrary coproduct of field spectra is,
over the target, the inclusion of the summands indexed by a subset. -/

/- The uniqueness of an isomorphism over a monomorphism is inherited from the generic slice API. -/

/- In the finite same-universe case, the product and coproduct presentations agree under the
canonical `sigmaSpec` identification. -/
#check Scheme.ProductSpectrum.sigmaSpecIso

#check Scheme.ProductSpectrum.subobjectOrderIso

