/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Length

/-!
# Length of an 𝒪_X-module at a point, via an étale scheme chart

The restriction of an `𝒪_X`-module to a scheme étale over an algebraic space, and the
Zariski-stalk length of that restriction, give the source's finite-nonzero-length predicate
without choosing a numeric `lengthAt` invariant.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

/- The restriction `F|_U` of an `𝒪_X`-module along an étale chart `φ : ofOver U ⟶ X` from a
scheme. -/

/- `etaleSchemeModule φ F` is the Zariski restriction of the étale pullback of `F`. -/

/- The length of `F` at a point of an étale scheme chart, as the length of the Zariski stalk of
`etaleSchemeModule φ F`. -/

/- `lengthOnEtaleChart` is the module length of the Zariski stalk of `etaleSchemeModule φ F`. -/

/- The length of `F` at `x ∈ |X|` is finite and nonzero: some étale scheme chart over `x` has
strictly positive finite Zariski-stalk length. -/

/- `hasFiniteNonzeroLengthAt F x` unpacks as existence of an étale scheme chart over `x` with
finite nonzero length. -/

/- A given étale scheme chart with finite nonzero length witnesses `hasFiniteNonzeroLengthAt`. -/

end AlgebraicGeometry.AlgebraicSpace.Modules
