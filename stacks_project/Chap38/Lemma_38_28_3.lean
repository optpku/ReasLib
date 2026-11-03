/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.FormalCompletion.Perfect

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.DerivedCategory
open DerivedTensor.Right
open RingedSite.Hom.DerivedAdjunction
open RingedSpace.ModuleDerived.KFlat

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

/- Lemma 38.28.3 (1): in Situation 38.28.1, for the object `K` obtained by
quasicoherent coreflection of the derived inverse limit and every perfect `E`,
`RΓ(X, K ⊗ᴸ E)` is perfect over the inverse-limit ring. -/

/- Lemma 38.28.3 (2): the canonical comparison from derived scalar extension of
`RΓ(X, K ⊗ᴸ E)` to `RΓ(Xₙ, ℱₙ ⊗ᴸ Lpₙ^*E)` is invertible. -/

/- Lemma 38.28.3 (3): in Situation 38.28.1, for every perfect `E`, the
derived global Hom `RHom_X(E, K)` is perfect over the inverse-limit ring. -/

/- Lemma 38.28.3 (4): the canonical comparison from derived scalar extension of
`RHom_X(E, K)` to `RHom_Xₙ(Lpₙ^*E, ℱₙ)` is invertible. -/

end AlgebraicGeometry.Scheme.DerivedQCoh
