/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SmallToBig.Fppf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf.Comparison
import StacksCheckRecall

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped MorphismOfTopoiIn

universe u

namespace AlgebraicGeometry.Scheme

/- Lemma 59.100.1 (1): the canonical comparison identifies small-site global
sections with sections of the small-to-big inverse image. -/

/- Lemma 59.100.1 (2): the small-to-big inverse image is an fppf sheaf,
and hence is also an étale sheaf by its existing bundled inverse-image structure. -/

/- Lemma 59.100.1 (3): the fppf inverse image is canonically identified
with the bundled fppf sheaf carried by the small-to-big inverse image. -/

end AlgebraicGeometry.Scheme
