/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.LocalizedModule.Submodule

/-!
# Localization of submodules and quotients

This module re-exports Mathlib's constructions for localizing a submodule at a
submonoid of the base ring and regarding it as a submodule over the localized ring.
It also re-exports the result that localizing a quotient agrees with taking the
quotient of the localized module by the localized submodule.
-/

@[expose] public section

universe u v

namespace Submodule

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end Submodule
