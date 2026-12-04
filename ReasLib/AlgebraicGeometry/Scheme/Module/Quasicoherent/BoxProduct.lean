/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.StructureSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.FourierMukai

/-!
# Ingredients for external tensor products of quasi-coherent modules

This module re-exports the structure-sheaf and Fourier–Mukai interfaces. These
bring together the monoidal structure on scheme modules and pullback on
quasi-coherent modules. Over a common base, the external tensor product uses
these operations to pull the two factors back along the projections from the
fiber product and then tensor them there.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.QCoh

end AlgebraicGeometry.Scheme.QCoh
