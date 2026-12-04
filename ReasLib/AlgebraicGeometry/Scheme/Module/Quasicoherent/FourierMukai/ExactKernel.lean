/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Abelian.RightDerived
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Affine.Diagonal
public import ReasLib.AlgebraicGeometry.Scheme.Module.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.ExactAdmissible
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.FourierMukai

/-!
# Exactness tools for quasi-coherent kernels

This module re-exports relative flatness for module sheaves, the categorical
interfaces for exact functors and right derived functors via injective
resolutions, and the affine diagonal criterion. It brings these together
with the scheme-module operations used for Fourier–Mukai transforms.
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
variable [HasInjectiveResolutions (Limits.pullback x y).Modules]

end AlgebraicGeometry.Scheme.QCoh
