/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.ProEtale.ExtensionByZero

/-!
# Pro-etale direct image imports

This module reexports the pro-etale extension-by-zero import interface. Its exports
include restriction on the pro-etale site, pullback of sheaves, and the scheme
morphism properties of being an open immersion, a closed immersion, or quasi-compact.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u u₁ v₁

namespace AlgebraicGeometry.Scheme

namespace ProEt

variable {U X : Scheme.{u}}

end ProEt

end AlgebraicGeometry.Scheme
