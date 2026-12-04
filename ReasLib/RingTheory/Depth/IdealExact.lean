/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import ReasLib.RingTheory.Depth.IdealExt

/-!
# Imports for ideal depth and short exact sequences

This module re-exports short complexes of modules together with the depth and
ideal-power predicates for studying depth along an ideal. It also exports the
module Ext and local cohomology APIs.
-/

@[expose] public section

open CategoryTheory
open scoped ENat

universe u v

namespace CategoryTheory.ShortComplex.ShortExact

variable {A : Type u} [CommRing A] [IsNoetherianRing A]
variable {S : ShortComplex (ModuleCat.{v} A)}
variable [Module.Finite A S.X₁] [Module.Finite A S.X₂] [Module.Finite A S.X₃]

end CategoryTheory.ShortComplex.ShortExact
