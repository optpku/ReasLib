/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.RelativeSpectrum.Glued
public import ReasLib.AlgebraicGeometry.Scheme.RelativeSpectrum.Construction
public import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-!
# The universal algebra map of the glued relative spectrum

The affine component is the canonical ring-to-global-sections map of `Spec`,
transported through the actual local identification of the glued scheme.
Sheaf gluing on the affine basis extends those maps to the universal algebra map.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite RingedSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}}

end AlgebraicGeometry.Scheme
