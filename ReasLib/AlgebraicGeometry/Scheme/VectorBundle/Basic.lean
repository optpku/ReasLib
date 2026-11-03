/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.Symmetric
public import ReasLib.AlgebraicGeometry.Scheme.RelativeSpectrum.Construction

/-!
# Vector bundles associated to quasi-coherent module sheaves

This file defines the total space and structural morphism of the vector bundle associated to a
quasi-coherent module sheaf, using an explicit chosen model of its relative spectrum.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}} (ℱ : S.Modules) [ℱ.IsQuasicoherent]

end AlgebraicGeometry.Scheme
