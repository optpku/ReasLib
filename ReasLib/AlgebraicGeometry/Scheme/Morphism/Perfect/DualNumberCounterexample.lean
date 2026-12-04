/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.DualNumber
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocallyOfType
public import ReasLib.RingTheory.RingHom.Perfect.Basic

/-!
# Dual numbers and perfect ring maps

This module reexports dual numbers and the affine-neighborhood formulation of local
properties of scheme morphisms. It also reexports perfect ring maps, which are
pseudo-coherent ring maps whose target has finite Tor dimension over the source.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.DualNumber

end AlgebraicGeometry.DualNumber
