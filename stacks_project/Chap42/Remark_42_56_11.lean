/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.K0.Support.ChernCharacter

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

/- Remark 42.56.11 (1): For `(S, δ)` as in Situation 42.7.1, `X` locally of finite type
over `S`, and a closed subscheme `Z ⊂ X`, if every irreducible component of `X` is
quasi-compact, localized Chern character induces a canonical additive and multiplicative
map `ch(Z ⟶ X, -) : K₀(D_{Z,perf}(O_X)) → ∏_{i≥0} Aⁱ(Z ⟶ X) ⊗ ℚ` sending a generator
`[E]` to `ch(Z ⟶ X, E)` and extending additively. -/

/- On a supported-perfect generator, the map is the localized Chern character
`ch(Z ⟶ X, E)`. -/

/- Derived-tensor multiplication on supported-perfect `K₀` is sent to self-intersection
convolution of localized Chern characters. -/

/- Remark 42.56.11 (2): If `X` is quasi-compact, the map `ch(Z ⟶ X, -)` has image
contained in `A^*(Z ⟶ X) ⊗ ℚ`. -/

