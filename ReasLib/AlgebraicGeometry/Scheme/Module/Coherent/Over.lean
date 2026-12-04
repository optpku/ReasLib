/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.Reconstruction
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Linearity
public import Mathlib.AlgebraicGeometry.Over

/-!
# Coherent and quasi-coherent modules over a base

This module re-exports coherent reconstruction and the linearity API for
quasi-coherent modules over a commutative base ring. Mathlib's category of
schemes over a fixed base supplies the setting for the structure morphisms.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
