/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ComplexChart
public import ReasLib.AlgebraicGeometry.Scheme.Module.Ideal.Eta.Derived
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect
import Mathlib.Tactic.CrossRefAttribute


/-!
# Derived eta and perfect complexes on divisor charts

This module re-exports the setting for derived eta associated to effective
Cartier ideal sheaves on schemes and the theory of perfect complexes of module
sheaves on ringed spaces. The divisor-chart imports supply affine-local
nonzerodivisor generators, derived sections on opens, and determinantal ideals
for eta presentations.
-/

@[expose] public section

open AlgebraicGeometry
open AlgebraicGeometry.RingedSpace.IdealSheaf.Eta.Derived

universe u

namespace AlgebraicGeometry.Scheme.IsGoodTriple

end AlgebraicGeometry.Scheme.IsGoodTriple
