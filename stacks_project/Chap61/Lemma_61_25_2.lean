/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.AffineIndEtaleTopos
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.AffineIndEtaleLowerShriek
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.ClosedImmersion

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.ProEt
open scoped CategoryTheory.MorphismOfTopoiIn

noncomputable section

universe u

variable {X Z : Scheme.{u}} [IsAffine X] [IsAffine Z] (i : Z ⟶ X) [IsClosedImmersion i]

/- Lemma 61.25.2: the morphism of topoi `i_proétale` of a closed immersion
of affine schemes equals the morphism of topoi associated to the fully faithful
cocontinuous functor `v`. -/

/- After restriction to affine ind-étale objects, inverse image along
`i_proétale` agrees with inverse image along `v`. -/

/- Lemma 61.25.2 (1): inverse image of a type-valued sheaf is the sheaf
associated to the presheaf `V ↦ F(v(V))`. -/

/- Lemma 61.25.2 (2): on a weakly contractible object `V` of `Z_app`,
`i⁻¹ F(V) = F(v(V))`. -/

/- Lemma 61.25.2 (3): inverse image on sheaves of types has a left adjoint
`i^{Sh}_!`, obtained by extending `h_V ↦ h_{v(V)}` from weakly contractible
objects. -/

/- Lemma 61.25.2 (4): inverse image on abelian sheaves has a left adjoint
`i_!`, obtained by extending `ℤ_V ↦ ℤ_{v(V)}` from weakly contractible
objects. -/

/- Lemma 61.25.2 (5): the unit `id ⟶ i⁻¹ i^{Sh}_!` is an isomorphism. -/

/- Lemma 61.25.2 (5): the unit `id ⟶ i⁻¹ i_!` is an isomorphism. -/

/- Lemma 61.25.2 (5): the counit `i⁻¹ i_* ⟶ id` is an isomorphism. -/

/- Lemma 61.25.2 (6): direct image `i_*` is fully faithful. -/

/- Lemma 61.25.2 (6): type-valued lower shriek `i^{Sh}_!` is fully faithful. -/

/- Lemma 61.25.2 (6): abelian lower shriek `i_!` is fully faithful. -/

