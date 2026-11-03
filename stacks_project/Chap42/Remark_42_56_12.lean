/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.K0.Support.Universal
import ReasLib.AlgebraicGeometry.Scheme.K0.DerivedChernClass
import ReasLib.AlgebraicGeometry.Scheme.K0.DerivedChernCharacter

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

/- Remark 42.56.12 (1): With Z = X, every perfect complex is supported on X, so
`K₀(D_{Z,perf}(O_X)) = K₀(D_perf(O_X)) = K₀(X)`. -/

/- Remark 42.56.12 (2): For `(S, δ)` as in Situation 42.7.1 and `X` locally of finite type
over `S`, if `X` is quasi-compact (or every irreducible component of `X` is quasi-compact),
derived total Chern classes induce `c : K₀(X) → ∏ Aⁱ(X)`. -/

/- On a perfect-complex generator, the map is the derived total Chern class. -/

/- Remark 42.56.12 (3): Under the same hypotheses, derived Chern characters induce a
ring homomorphism `ch : K₀(X) → ∏ Aⁱ(X) ⊗ ℚ`. -/

/- On a perfect-complex generator, the ring homomorphism is the derived Chern character. -/

/- The canonical map `K₀(Vect(X)) → K₀(X)` sending a finite locally free module to itself
as a perfect complex in degree 0. -/

/- Remark 42.56.12 (4): The diagram relating vector-bundle and perfect-complex total Chern
classes commutes. -/

/- Remark 42.56.12 (5): The diagram relating vector-bundle and perfect-complex Chern
characters commutes. -/

