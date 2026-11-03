/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import ReasLib.Algebra.Category.ModuleCat.CharacterModule.Functor
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Monomorphisms and epimorphisms under character duality

Character duality exchanges injective and surjective module maps. This leaf
packages the resulting `Mono`/`Epi` criteria and installs the coherent
instances for the canonical bundled maps.
-/

open CategoryTheory

universe u v

namespace CharacterModule

section Commutative

variable (R : Type u) [CommRing R]
variable {M N : ModuleCat.{v} R}

/- Proof strategy: combine `ModuleCat.mono_iff_injective`,
`ModuleCat.epi_iff_surjective`, and
`CharacterModule.dual_injective_iff_surjective`. -/

/- Proof strategy: combine `ModuleCat.epi_iff_surjective`,
`ModuleCat.mono_iff_injective`, and
`CharacterModule.dual_surjective_iff_injective`. -/

/- Proof strategy: apply `mono_dualMap_iff_epi`. -/

/- Proof strategy: apply `epi_dualMap_iff_mono`. -/

/- Proof strategy: rewrite with `functor_map_op` and infer
`dualMap_mono`. -/

/- Proof strategy: rewrite with `functor_map_op` and infer
`dualMap_epi`. -/

end Commutative

section Opposite

variable (R : Type u) [Ring R]
variable {M N : ModuleCat.{v} R}

/- Proof strategy: use the ModuleCat mono/epi criteria and the underlying
additive-character injectivity criterion. -/

/- Proof strategy: use the ModuleCat mono/epi criteria and the underlying
additive-character surjectivity criterion. -/

/- Proof strategy: apply `mono_dualOppositeMap_iff_epi`. -/

/- Proof strategy: apply `epi_dualOppositeMap_iff_mono`. -/

/- Proof strategy: rewrite with `opFunctor_map_op` and infer
`dualOppositeMap_mono`. -/

/- Proof strategy: rewrite with `opFunctor_map_op` and infer
`dualOppositeMap_epi`. -/

end Opposite

end CharacterModule
