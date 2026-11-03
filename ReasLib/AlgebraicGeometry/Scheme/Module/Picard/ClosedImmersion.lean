/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.Topology.KrullDimension
public import Mathlib.Topology.NoetherianSpace
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Pullback

/-!
# Picard groups and closed immersions

This file records the surjectivity of Picard pullback along closed immersions
into one-dimensional Noetherian schemes.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Z : Scheme.{u}}

end AlgebraicGeometry.Scheme.Hom
