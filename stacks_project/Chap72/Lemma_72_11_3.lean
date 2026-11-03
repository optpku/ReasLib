/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Geometrically.Reduced.Etale
import StacksCheckRecall

/-!
# Geometric reducedness of algebraic spaces via étale scheme charts

An algebraic space over a field is geometrically reduced if and only if some,
equivalently any, étale morphism from a scheme is geometrically reduced on the
source, with surjectivity required only for the existence of one such chart.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace CommRingCat

noncomputable section

universe u

/- Lemma 72.11.3: let `k` be a field and let `X` be an algebraic space over `k`.
The following are equivalent: `X` is geometrically reduced; there exists a
surjective étale morphism `U ⟶ X` with `U` a scheme such that `U` is
geometrically reduced; and every étale morphism `U ⟶ X` with `U` a scheme has
`U` geometrically reduced. -/

/- `X` is geometrically reduced if and only if some surjective étale morphism
from a scheme is geometrically reduced on the source. -/

/- `X` is geometrically reduced if and only if every étale morphism from a
scheme is geometrically reduced on the source. -/

