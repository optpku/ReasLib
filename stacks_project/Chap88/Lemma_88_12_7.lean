/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.FiniteTypeOnReduction
import StacksCheckRecall

/-!
# Finite type on reductions of locally countably indexed formal algebraic spaces

Lemma 88.12.7 records that a morphism of locally countably indexed formal
algebraic spaces is finite type on reduction in the sense of Lemma 88.12.1
on étale affine charts if and only if the induced map of reductions is
locally of finite type as a morphism of algebraic spaces.
-/

@[expose] public section

universe u v

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.ChosenBigFppfSite IsFormalAlgebraicSpace TopologicalRing RingHom
open AlgebraicGeometry.IsLocallyCountablyIndexed

/- Lemma 88.12.7: Let `S` be a scheme. Let `f : X ⟶ Y` be a morphism of
locally countably indexed formal algebraic spaces over `S`. The following are
equivalent: `etaleAffineLocally (fun φ ↦ φ.IsFiniteTypeOnReduction) f`, that
every étale affine-chart square over `f` has top arrow corresponding to a
morphism of `WAdm^count` that is finite type on reduction; `existsCoverOnTarget
(fun φ ↦ φ.IsFiniteTypeOnReduction) f`, that some covering `{Y_ j ⟶ Y}` as in
Definition 87.11.1 has, for each `j`, a covering `{X_ ji ⟶ Y_ j ×_Y X}` as in
Definition 87.11.1 whose maps `X_ ji ⟶ Y_ j` correspond to morphisms of
`WAdm^count` that are finite type on reduction; `existsCoverOnSource
(fun φ ↦ φ.IsFiniteTypeOnReduction) f`, that some covering `{X_ i ⟶ X}` as in
Definition 87.11.1 factors as `X_ i ⟶ Y_ i ⟶ Y` with each `Y_ i` an affine
formal algebraic space, each `Y_ i ⟶ Y` representable by algebraic spaces and
étale, and each `X_ i ⟶ Y_ i` corresponding to a morphism of `WAdm^count` that
is finite type on reduction; and `locallyOfFiniteTypeOnReduction f`, that the
induced map of reductions `f_red : X_red ⟶ Y_red` is locally of finite type. -/

