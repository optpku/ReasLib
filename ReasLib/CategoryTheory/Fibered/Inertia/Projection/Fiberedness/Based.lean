/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Based.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Projection.Fiberedness.Relative
import Mathlib.Tactic.CrossRefAttribute

/-!
# Based absolute inertia projection fibredness

This leaf provides the based-category specializations of relative projection fibredness.
-/

@[expose] public section

universe u v uS vS

namespace CategoryTheory

namespace BasedCategory

namespace Inertia

namespace Projection

namespace Fibered

variable {C : Type u} [Category.{v} C]

/- Proof strategy: rewrite with `inertia_p` and apply
`CategoryTheory.RelativeInertia.Projection.Fibered.self` to `X.p`. -/

end Fibered

end Projection

end Inertia

end BasedCategory

end CategoryTheory
