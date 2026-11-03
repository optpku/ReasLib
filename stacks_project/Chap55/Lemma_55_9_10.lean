/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.SpecialFiber.Genus

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

/- Lemma 55.9.10: In Situation 55.9.3, if `d` is the gcd of the special-fibre
multiplicities and `D` is the normalized effective Cartier divisor, then
`1 - g_C = d * [κ : k] * (1 - g_D)`, where `κ` is the global-sections field of `D`.
The two genera are the degree-one cohomology finranks of the structure sheaves:
`g_C` over `K` via `C.hom`, and `g_D` over `κ` via `D.subscheme.toSpecΓ`. -/

