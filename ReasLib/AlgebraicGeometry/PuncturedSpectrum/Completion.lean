/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.PuncturedSpectrum
public import ReasLib.CategoryTheory.Monoidal.Picard
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.Topology.Sheaves.Abelian.Sheafification
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.Monoidal
public import ReasLib.RingTheory.Depth
public import Mathlib.RingTheory.AdicCompletion.LocalRing

/-!
# Completion of punctured spectra

The maximal-ideal adic completion of a Noetherian local ring induces a morphism
between its punctured spectrum and the punctured spectrum of the completion.
-/

@[expose] public section

open AlgebraicGeometry IsLocalRing
open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.PuncturedSpectrum

variable (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]

/-- The affine-spectrum morphism induced by completion at the maximal ideal. -/
noncomputable def completionSpecMap :
    Spec (CommRingCat.of (AdicCompletion (maximalIdeal A) A)) ⟶
      Spec (CommRingCat.of A) :=
  Spec.map
    (CommRingCat.ofHom (algebraMap A (AdicCompletion (maximalIdeal A) A)))

end AlgebraicGeometry.PuncturedSpectrum
