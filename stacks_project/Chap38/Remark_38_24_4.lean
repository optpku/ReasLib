/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Module.Flat.Flattening.Local.Complete
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules.Flattening

/- Remark 38.24.4: if `f` and `ℱ` are of finite type, `E` is the whole closed
fibre, and the base is the spectrum of a Noetherian complete local ring, the
closed flattening subscheme of Lemma 38.24.3 can alternatively be constructed
after passing to a finite affine open cover. In the affine case it is built over
the Artinian truncations by powers of the maximal ideal and then recovered from
their inverse limit. -/

end AlgebraicGeometry.Scheme.Modules.Flattening
