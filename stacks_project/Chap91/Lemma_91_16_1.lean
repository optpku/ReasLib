/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Successive
import StacksCheckRecall

/-!
# Lifting a complex of modules along a surjection of ring sheaves

On a site, a locally surjective map of ring sheaves, a termwise-flat successive family of
𝒪-modules vanishing in high degree, and maps to a homology-bounded complex of 𝒪₀-modules
that induce a chain map after extension of scalars, lift to a termwise-flat successive
family whose extension is a quasi-isomorphic complex.
-/

@[expose] public section

open CategoryTheory
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace SheafOfModules.RingedSite.Successive

/- Lemma 91.16.1: Let `C` be a site and `π : 𝒪 ⟶ 𝒪₀` a surjection of sheaves of rings.
Given a termwise-flat successive family `G` of `𝒪`-modules with `G.X n = 0` for `n ≫ 0`,
a complex `K₀` of `𝒪₀`-modules with `Hⁿ(K₀) = 0` for `n ≫ 0`, and maps of `𝒪`-modules
`G.X n ⟶ (restrictionAlong π).obj (K₀.X n)` inducing a complex `G ⊗_𝒪 𝒪₀` and a chain
map to `K₀`, there exist a termwise-flat successive family `F` of `𝒪`-modules vanishing
for `n ≫ 0`, a morphism `G ⟶ F` of successive objects, and maps
`F.X n ⟶ (restrictionAlong π).obj (K₀.X n)` recovering the given maps by composition,
such that `F ⊗_𝒪 𝒪₀` is a complex and the induced map `F ⊗_𝒪 𝒪₀ ⟶ K₀` is a
quasi-isomorphism. -/

end SheafOfModules.RingedSite.Successive
