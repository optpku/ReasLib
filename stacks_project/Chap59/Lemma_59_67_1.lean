/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Nonvanishing
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Sheaf
open AlgebraicGeometry
open AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

/- Lemma 59.67.1: the source-facing statement is supplied by the reusable
inverse-limit étale cohomology nonvanishing theorem. -/

/- The inverse-image coefficient transport is supplied by
the reusable theorem with all inverse-system hypotheses retained. -/

/- The direct-image coefficient transport is supplied by
the reusable theorem with all inverse-system hypotheses retained. -/

end AlgebraicGeometry.Scheme.Etale

end
