/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.IdealPower.Sections.Counterexamples
import StacksCheckRecall

@[expose] public section

universe u

namespace AlgebraicGeometry.Scheme.Modules

/- Example 28.25.2 (1): for the ring
`A = k[x, y, z₁, z₂, ...]/(x ^ n * zₙ | n ≥ 1)` and the ideal `I = (x)`, the canonical map
`colim_n Hom_A(I ^ n, A) → Γ(Spec(A) \ V(I), Ã)` is not surjective. -/

/- Example 28.25.2 (2): for the ring
`A = k[f, g, x, y, {aₙ, bₙ}]/(f * y - g * x, aₙ * f ^ n + bₙ * g ^ n)` and the ideal
`I = (f, g)`, the canonical map `colim_n Hom_A(I ^ n, A) → Γ(Spec(A) \ V(I), Ã)` is not
surjective. -/

end AlgebraicGeometry.Scheme.Modules
