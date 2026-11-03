/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.PseudoCoherent
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Localization

@[expose] public section

/-!
# Local strict-perfect approximations on ringed sites

This module gives the localized strict-perfect approximation interface used to characterize
pseudo-coherent derived module sheaves.
-/

open CategoryTheory
open CategoryTheory.Limits
open ComplexShape

noncomputable section

universe u v w

set_option checkBinderAnnotations false

namespace RingedSite.DerivedCategory

section

variable [UnivLE.{max u v, w}]

section Relocalization

end Relocalization

section Descent

end Descent

end

end RingedSite.DerivedCategory
