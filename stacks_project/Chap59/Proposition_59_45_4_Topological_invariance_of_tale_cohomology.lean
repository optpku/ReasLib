/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.TopologicalInvariance
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.TopologicalInvariance
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory

universe u

/- Proposition 59.45.4 (Topological invariance of étale cohomology) (1):
a universal homeomorphism identifies the small étale sites, including their
covering sieves. -/

/- Proposition 59.45.4 (Topological invariance of étale cohomology) (2):
a universal homeomorphism identifies the étale topoi. -/

/- Proposition 59.45.4 (Topological invariance of étale cohomology) (3):
étale cohomology of an abelian sheaf is identified with that of its restriction
along a universal homeomorphism. -/

end
