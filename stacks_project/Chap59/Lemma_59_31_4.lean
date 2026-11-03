/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.AbelianSupport
import StacksCheckRecall

open CategoryTheory Opposite
open AlgebraicGeometry

@[expose] public section

universe u

namespace AlgebraicGeometry.Scheme.Etale

/- Lemma 59.31.4 (1): the support of a section of an abelian sheaf on the small étale
site is closed. -/

/- Lemma 59.31.4 (2): the support of a sum of sections is contained in the union of
their supports. -/

/- Lemma 59.31.4 (3): a morphism of abelian sheaves cannot enlarge the support of a
local section. -/

/- Lemma 59.31.4 (4): the support of an abelian sheaf is the union of the images of
the supports of all its local sections. -/

/- Lemma 59.31.4 (5): a surjective morphism of abelian sheaves gives the reverse
inclusion of supports. -/

/- Lemma 59.31.4 (6): an injective morphism of abelian sheaves gives an inclusion of
supports. -/

end AlgebraicGeometry.Scheme.Etale

end
