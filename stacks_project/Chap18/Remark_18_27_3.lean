/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pullback.InternalHom
import StacksCheckRecall

/-!
# Remark 18.27.3 compatibility entry point

The pullback--internal-Hom comparison and its naturality API are owned by
`ReasLib.AlgebraicGeometry.RingedSite.Module.Pullback.InternalHom`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalClosed

noncomputable section

universe uX vX uY vY w z

namespace RingedSite.Hom

/- Remark 18.27.3: pullback of an internal Hom maps canonically to the internal Hom of the
pullbacks. -/

/- The reusable owner also packages these components as a natural transformation in `G`. -/

end RingedSite.Hom
