/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Coherent.Noetherian
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {S : Scheme.{u}} (X : AlgebraicSpace S) [IsLocallyNoetherian X]

/- Lemma 69.12.2 (1): on a locally Noetherian algebraic space `X` over a scheme `S`, an
`𝒪_X`-module `F` is coherent iff it is a quasi-coherent finite type `𝒪_X`-module. -/

/- Lemma 69.12.2 (2): on a locally Noetherian algebraic space, coherence of an `𝒪_X`-module is
equivalent to finite presentation. -/

/- Lemma 69.12.2 (3): `F` is coherent iff for every étale morphism `φ : ofOver U ⟶ X` from a
scheme, the pullback `(pullback φ).obj F` is coherent. -/

/- Lemma 69.12.2 (4): `F` is coherent iff there exists a surjective étale morphism
`φ : ofOver U ⟶ X` from a scheme such that `(pullback φ).obj F` is coherent. -/

/- Lemma 69.12.2 (5): in particular the structure module `𝒪_X` is coherent. -/

/- The structure module of a locally Noetherian algebraic space is canonically coherent. -/

/- Invertible modules on a locally Noetherian algebraic space are canonically coherent. -/

/- Finite locally free modules on a locally Noetherian algebraic space are canonically
coherent. -/

end AlgebraicGeometry.AlgebraicSpace.Modules
