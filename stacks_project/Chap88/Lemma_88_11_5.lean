/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.AdicStarFiniteType
import StacksCheckRecall

/-!
# Finite type morphisms of locally adic* formal algebraic spaces

Lemma 88.11.5 records that a morphism of locally adic* formal algebraic
spaces is locally of finite type if and only if its étale affine charts, or
some Definition 87.11.1 covering of the target or of the source, correspond
to adic topologically finite-type maps of `WAdm^{adic*}`.
-/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.ChosenBigFppfSite TopologicalRing RingHom

namespace AlgebraicGeometry.IsLocallyAdicStar

/- Lemma 88.11.5: Let `S` be a scheme. Let `f : X ⟶ Y` be a morphism of
locally adic* formal algebraic spaces over `S`. The following are equivalent:
`etaleAffineLocally (fun φ ↦ φ.IsAdicHom ∧ φ.TopologicallyOfFiniteType) f`,
that every commutative square of affine formal algebraic spaces over `f` with
representable étale vertical arrows has top arrow corresponding to an adic
topologically finite-type map `B →+* A` of `WAdm^{adic*}`;
`existsCoverOnTarget (fun φ ↦ φ.IsAdicHom ∧ φ.TopologicallyOfFiniteType) f`,
that some covering `{Y_ j ⟶ Y}` as in Definition 87.11.1 has, for each `j`, a
covering `{X_ ji ⟶ Y_ j ×_Y X}` as in Definition 87.11.1 whose maps
`X_ ji ⟶ Y_ j` correspond to adic topologically finite-type maps of
`WAdm^{adic*}`;
`existsCoverOnSource (fun φ ↦ φ.IsAdicHom ∧ φ.TopologicallyOfFiniteType) f`,
that some covering `{X_ i ⟶ X}` as in Definition 87.11.1 factors as
`X_ i ⟶ Y_ i ⟶ Y` with each `Y_ i` an affine formal algebraic space, each
`Y_ i ⟶ Y` representable by algebraic spaces and étale, and each
`X_ i ⟶ Y_ i` corresponding to an adic topologically finite-type map of
`WAdm^{adic*}`; and `IsLocallyCountablyIndexed.LocallyOfFiniteType f`. -/

end AlgebraicGeometry.IsLocallyAdicStar
