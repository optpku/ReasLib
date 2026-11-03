/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.FlatOver.BaseChange
import StacksCheckRecall

/-!
# Base change of relatively flat modules on algebraic spaces

In a cartesian square of algebraic spaces, relative flatness of a quasi-coherent module at a
point is preserved by pullback, and is reflected when the base morphism is flat at the image
point. In particular, global relative flatness is preserved by pullback.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace
open CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

/- Lemma 67.31.3 (1): in a cartesian square of algebraic spaces, relative flatness of a
quasi-coherent module at a point is preserved by pullback. -/

/- Lemma 67.31.3 (2): in a cartesian square of algebraic spaces, relative flatness of a
quasi-coherent module at a point is reflected when the base morphism is flat at the image of
that point. -/

/- Lemma 67.31.3 (3): in a cartesian square of algebraic spaces, global relative flatness of a
quasi-coherent module is preserved by pullback. -/

end AlgebraicGeometry.AlgebraicSpace.Modules
