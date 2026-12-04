/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Tilde

/-!
# Module sheaves on affine schemes

This module re-exports the tilde construction, which associates to an
`R`-module `M` a module sheaf on `Spec R` whose sections are locally fractions.
It also exports the adjunction in which taking global sections is right
adjoint to this construction.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

end AlgebraicGeometry.Scheme.Modules
