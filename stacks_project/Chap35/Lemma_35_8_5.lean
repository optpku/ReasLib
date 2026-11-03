/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.PullbackSections

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u

/- Lemma 35.8.5 (1): inverse image from the small Zariski site to the big
`τ`-site is the `τ`-sheafification of `f : T ⟶ S ↦ Γ(T, f^*F)`. -/

/- The big-site presheaf in the first clause is exactly the module presheaf
`f : T ⟶ S ↦ Γ(T, f^*F)`. -/

/- Lemma 35.8.5 (2): inverse image from the small Zariski site to the small
étale site is the étale sheafification of `f : T ⟶ S ↦ Γ(T, f^*F)`. -/

/- The small-étale presheaf in the second clause is exactly the module
presheaf `f : T ⟶ S ↦ Γ(T, f^*F)`. -/

/- Lemma 35.8.5 (3): for non-Zariski `τ`, inverse image from the small étale
site to the big `τ`-site is the `τ`-sheafification of
`f : T ⟶ S ↦ Γ(T, f_small^*G)`. -/

/- Objectwise, the presheaf in the third clause has value
`Γ(T, f_small^*G)`. -/

/- Restriction in the presheaf of the third clause is the canonical pullback
restriction map. -/

