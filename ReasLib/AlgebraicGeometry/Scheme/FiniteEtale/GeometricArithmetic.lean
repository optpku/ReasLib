/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FundamentalGroup.OverField
public import Mathlib.CategoryTheory.Galois.IsFundamentalgroup
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.AlgebraicGeometry.Limits

/-!
# Imports for geometric and arithmetic fundamental groups

For schemes over a field, this module re-exports the maps taking geometric points
from the base change over an algebraic closure to the original scheme and from
there to the spectrum of the ground field. It also brings in fundamental groups
of Galois categories, the theory of clopen subsets of connected spaces, and limits
of schemes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.PreGaloisCategory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open scoped FintypeCatDiscrete

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

end AlgebraicGeometry.SchemeOverField
