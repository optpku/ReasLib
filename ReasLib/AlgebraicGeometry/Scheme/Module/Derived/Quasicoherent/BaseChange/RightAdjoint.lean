/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.BaseChange

/-!
# Derived base change and adjunction mates

This module re-exports the Tor-independent derived base change interface and the
derived pullback–pushforward adjunction for complexes with quasi-coherent cohomology.
It also exports the mates correspondence, which transports natural transformations
across adjunctions.
-/

public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh.BaseChange

variable {X' X Y' Y : Scheme.{u}}

end AlgebraicGeometry.Scheme.DerivedQCoh.BaseChange
