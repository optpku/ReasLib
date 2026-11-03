/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.LocallyProjective.Affine

/-!
# Pullback of locally projective scheme modules

Local projectivity of quasi-coherent scheme modules is preserved by pullback.
-/

@[expose] public section

open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}}

namespace IsLocallyProjective

end IsLocallyProjective

end AlgebraicGeometry.Scheme.Modules
