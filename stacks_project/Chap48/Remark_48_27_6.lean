/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ProperDualizingComplex.SerrePairing

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

/- Remark 48.27.6
For a proper Cohen–Macaulay equidimensional scheme `X` over a field `k` of dimension `d`,
and a finite locally free `O_X`-module `E` with dual `Eᵛ`, the pairing
`Hⁱ(X, ω_X ⊗ Eᵛ) × Hᵈ⁻ⁱ(X, E) ⟶ k` given by `t((1 ⊗ ε)(ξ ∪ η))` is perfect. -/

