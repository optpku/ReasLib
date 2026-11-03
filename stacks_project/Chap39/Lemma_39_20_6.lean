/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidScheme.QuotientSheaf.Pullback
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidScheme

/- Lemma 39.20.6 (1): the quotient-sheaf comparison for a restricted groupoid is
injective on sections over every scheme over the base. -/

/- Lemma 39.20.6 (2): local surjectivity of the saturation morphism makes the
quotient-sheaf comparison an isomorphism. -/

/- Lemma 39.20.6 (3): a covering saturation morphism makes the quotient-sheaf
comparison an isomorphism. -/

/- Lemma 39.20.6 (4): local surjectivity of the restricting morphism makes the
quotient-sheaf comparison an isomorphism. -/

/- Lemma 39.20.6 (5): a covering restricting morphism makes the quotient-sheaf
comparison an isomorphism. -/

end AlgebraicGeometry.GroupoidScheme
