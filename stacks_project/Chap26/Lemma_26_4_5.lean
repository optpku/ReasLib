/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.ClosedSubspace.Comparison
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry

namespace AlgebraicGeometry.LocallyRingedSpace

/- Lemma 26.4.5: a closed immersion is uniquely isomorphic over the target to the associated
closed subspace defined by its kernel ideal. -/

#check ClosedSubspace.IsAssociated.overHom_subsingleton
#check ClosedSubspace.IsAssociated.overIso_subsingleton

end AlgebraicGeometry.LocallyRingedSpace
