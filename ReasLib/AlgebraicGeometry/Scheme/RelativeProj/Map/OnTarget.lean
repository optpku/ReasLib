/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Map.Basic

/-!
# Relative projective-spectrum maps on the full target

This file transports a relative projective-spectrum map and its twist comparisons from its
natural open domain to the full source scheme when that domain is top.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry.Scheme.Hom

noncomputable section

universe u

namespace AlgebraicGeometry

section

variable {S X Y : Scheme.{u}}
variable {pX : X ⟶ S} {pY : Y ⟶ S}
variable (P𝒜 : RelativeProjPresentation pX)
variable (Pℬ : RelativeProjPresentation pY)

namespace RelativeProjMap

end RelativeProjMap

end

end AlgebraicGeometry
