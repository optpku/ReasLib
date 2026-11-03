/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Extension
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

/- Remark 111.36.8 (1): if `j : U ⟶ X` is a quasi-compact immersion, then any
quasi-coherent sheaf on `U` is the pullback of a quasi-coherent sheaf on `X`.
The preceding affine exercise is easier and should not use these general facts. -/

/- Remark 111.36.8 (2): if `X` is a Noetherian scheme and `U ⊆ X` is open, then any
coherent sheaf on `U` is the restriction of a coherent sheaf on `X`. -/

end AlgebraicGeometry.Scheme.Modules
