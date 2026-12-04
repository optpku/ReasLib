/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.CanonicalExtension
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Algebraization.Affine
public import ReasLib.CategoryTheory.InverseSystem.MittagLeffler
public import ReasLib.RingTheory.Topology.Adic.InverseLimit

/-!
# Section systems and the Mittag-Leffler condition

This module re-exports the section systems used in canonical extension and the
completion infrastructure for affine algebraization. It brings these together
with the Mittag-Leffler condition on transition images and the filtration on
an inverse limit given by the kernels of its projections.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.SequentialInverseSystem
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.CoherentFormalModules

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

end AlgebraicGeometry.Scheme.CoherentFormalModules
