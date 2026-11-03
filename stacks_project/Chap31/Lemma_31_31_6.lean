/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.ProjectiveBundle.ConormalComparison
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

/- Lemma 31.31.6 (1): for a quasi-coherent module `ℰ` on a scheme `X`, sections of its
symmetric projective bundle correspond bijectively to invertible quotient classes of `ℰ`. -/

/- Lemma 31.31.6 (2): the lift-to-quotient-class correspondence commutes with arbitrary
precomposition. -/

/- Lemma 31.31.6 (3): every section of a symmetric projective-bundle presentation is a closed
immersion. -/

/- Lemma 31.31.6 (4): a quotient representative corresponding to a section has a canonical
conormal morphism whose target is the conormal sheaf of the section in the original projective
bundle. -/

/- Lemma 31.31.6 (5): the canonical conormal morphism of a section is an isomorphism. -/

/- Lemma 31.31.6 (6): the explicit conormal morphisms commute with arbitrary base change, with
the pulled-back representative and its class equality constructed canonically. -/

end AlgebraicGeometry.Scheme
