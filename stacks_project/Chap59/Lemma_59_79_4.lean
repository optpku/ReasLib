/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.ClosedImmersion
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Etale AlgebraicGeometry.Scheme.Etale.ClosedImmersion

universe u

/- Lemma 59.79.4 (1): exact small-étale direct image agrees with every total
right-derived model of that functor. -/

/- Lemma 59.79.4 (2): derived small-étale direct image induces the equivalence
`D(Z_étale) ⥤ D_Z(X_étale)`. -/

/- Lemma 59.79.4 (3): restricted small-étale inverse image is the quasi-inverse
of the supported direct-image equivalence. -/

/- Lemma 59.79.4 (4): on supported derived objects, inverse image agrees with
the genuine total right-derived functor of concrete sections with support. -/

