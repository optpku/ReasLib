/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Order.WithBotTop
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Completion.Local
public import ReasLib.RingTheory.Depth

/-!
# Local completion and module depth

This module re-exports the local rings and adically completed stalk rings used in
affine algebraization, together with the extensions of the defining and maximal
ideals. It also exports module depth via regular sequences and the order
types obtained by adjoining top and bottom elements.
-/

@[expose] public section

open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.CoherentFormalModules

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

end AlgebraicGeometry.Scheme.CoherentFormalModules
