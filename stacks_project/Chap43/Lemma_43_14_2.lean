/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Tor.Regular
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

/- Lemma 43.14.2 (1): the Tor sheaves of two coherent modules on a nonsingular variety are coherent. -/

/- Lemma 43.14.2 (2): the stalk of the Tor sheaf is isomorphic to Tor of the two stalk modules over the local ring. -/

/- Lemma 43.14.2 (3): the support of a Tor sheaf is contained in the intersection of the supports of its two arguments. -/

/- Lemma 43.14.2 (4): Tor vanishes in every degree strictly larger than the dimension of the nonsingular variety. -/

end AlgebraicGeometry.SchemeOverField
