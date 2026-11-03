/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.ProperSmoothCurve
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Hom
open CategoryTheory.Sheaf

noncomputable section

universe u

section

-- Local instance justification (defeq pin): `HasInjectiveResolutions` and `Functor.rightDerived` pin the Abelian-induced `Preadditive`/`HasZeroMorphisms` instances for defeq of `(etaleModulePushforward f Λ).rightDerived`.
attribute [local instance 2000] Abelian.toPreadditive Preadditive.preadditiveHasZeroMorphisms

open AlgebraicGeometry.Scheme.Etale

/- Lemma 63.13.3: if `f : X ⟶ S` is a proper smooth morphism of schemes with
geometrically connected fibres of dimension `1`, `Λ` is a Noetherian ring, and
`M` is a finite `Λ`-module annihilated by an integer `n > 0`, then each higher
direct image of the constant sheaf of `M` is a constructible sheaf of `Λ`-modules
on the small étale site of `S`. -/

end
