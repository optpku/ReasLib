/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.K0.Support.ChernClass

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

/- Remark 42.56.10: For `(S, δ)` as in Situation 42.7.1, `X` locally of finite type
over `S`, and a closed subscheme `Z ⊂ X`, if `X` is quasi-compact (or more generally
every irreducible component of `X` is quasi-compact), localized Chern classes induce
a canonical map `c(Z ⟶ X, -) : K₀(D_{Z,perf}(O_X)) → A⁰(X) × ∏_{i≥1} Aⁱ(Z ⟶ X)`
sending a generator `[E]` to `1 + c₁(Z ⟶ X, E) + c₂(Z ⟶ X, E) + ⋯` and extending
multiplicatively for the product of Remark 42.34.7. -/

/- On a supported-perfect generator, the map is the mixed cutoff series
`1 + c₁(Z ⟶ X, E) + c₂(Z ⟶ X, E) + ⋯`. -/

/- Addition in supported-perfect `K₀` is sent to convolution multiplication of
mixed total Chern classes. -/

