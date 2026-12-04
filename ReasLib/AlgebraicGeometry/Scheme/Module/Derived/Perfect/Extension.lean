/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.PseudoCoherent.Extension
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.CohomologyDetection
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Tensor.Right
import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Characterization
import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.TorDimension.FlatCokernel
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.TFAE
import ReasLib.CategoryTheory.Pretriangulated.Triangle.Split

/-!
# Extension and cohomology of perfect complexes

This module re-exports the pseudo-coherent extension interface for quasi-compact
opens in affine schemes. It also exposes perfect duality and derived Ext for
cohomology detection, together with the fixed-right derived tensor interface
for complexes with quasi-coherent cohomology.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits RingedSpace.Hom.IsFlat

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

end AlgebraicGeometry.Scheme.DerivedQCoh
