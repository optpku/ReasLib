/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedSubset.Derived.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Affine

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

/-- The closed subset of `Spec A` cut out by an ideal `I`. -/
def affineZeroLocus {A : CommRingCat.{u}} (I : Ideal A) :
    TopologicalSpace.Closeds (Spec A) :=
  ⟨PrimeSpectrum.zeroLocus (I : Set A), PrimeSpectrum.isClosed_zeroLocus _⟩

namespace DerivedQCoh

end DerivedQCoh

end AlgebraicGeometry.Scheme
