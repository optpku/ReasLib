/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.AssociatedHomology

/-!
# Lemma 84.7.3

Homology of `π_X^*` and `a_X^*` of a 3-term complex of quasi-coherent
`𝒪_X`-modules: the étale homology sheaf is `ε_{X,*}` of the fppf homology
sheaf, and both have vanishing positive cohomology on affine objects of
`(Spaces/X)_étale`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.AssociatedModule
open AlgebraicGeometry.AlgebraicSpace.Etale
open AlgebraicGeometry.AlgebraicSpace.Fppf
open RingedSite.Hom

noncomputable section

universe u

/- Lemma 84.7.3 (1): `H_étale = ε_{X,*} H_fppf` as module sheaves on
`(Spaces/X)_étale`. -/

/- Lemma 84.7.3 (2): `H^{p+1}_étale(U, H_étale) = 0` for every affine object
`U` of `(Spaces/X)_étale` and every `p : ℕ`. -/

/- Lemma 84.7.3 (3): `H^{p+1}_fppf(U, H_fppf) = 0` for every affine object
`U` of `(Spaces/X)_étale` and every `p : ℕ`. -/

end

end
