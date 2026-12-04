/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Pullbacks
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Affine.Diagonal
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Admissible
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.FourierMukai

/-!
# Quasi-coherent tools for Fourier–Mukai representability

This module re-exports the basic operations for integral transforms together
with the exact functor and product interfaces for quasi-coherent modules.
It also exposes scheme fiber products and the morphism APIs for affine
diagonals, quasi-compactness, and quasi-separatedness.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.QCoh

variable {R : Type u} [CommRing R]
variable {X Y : Scheme.{u}}
variable (x : X ⟶ Spec (CommRingCat.of R)) (y : Y ⟶ Spec (CommRingCat.of R))
variable [CompactSpace X] [IsAffineHom (prod.lift (𝟙 X) (𝟙 X))]
variable (F : Scheme.QCoh X ⥤ Scheme.QCoh Y) 

end AlgebraicGeometry.Scheme.QCoh
