/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Normalization.GeometricallyNormalModel

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Normalization

/- Lemma 55.8.2 (1): the normalization morphism of a flat finite-type model of a
geometrically normal variety over the fraction field of a discrete valuation ring is finite. -/

/- Lemma 55.8.2 (2): after base change to the maximal-ideal completion of the discrete
valuation ring, the base change of the model's normalization is the normalization of the
base-changed model, compatibly over that model. -/

/- Lemma 55.8.2 (3): every completed local ring of the normalization of a flat finite-type
model of a geometrically normal variety is normal. -/

end AlgebraicGeometry.Scheme.Normalization
