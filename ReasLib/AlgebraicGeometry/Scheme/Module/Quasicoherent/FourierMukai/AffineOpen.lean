/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.AffineOpenCoproductLinear
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.FourierMukai.Naturality
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Affine.Diagonal

/-!
# Affine-open tools for quasi-coherent modules

This module re-exports tools for open immersions, quasi-coherent pushforward,
and stalks, alongside naturality for functors restricted to full subcategories.
It also makes available the affine diagonal criterion for affineness of a
morphism from an affine scheme.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.ObjectProperty
open AlgebraicGeometry
open AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.QCoh

variable {R : Type u} [CommRing R] {X Y : Scheme.{u}}
variable (x : X ⟶ Spec (CommRingCat.of R)) (y : Y ⟶ Spec (CommRingCat.of R))

end AlgebraicGeometry.Scheme.QCoh
