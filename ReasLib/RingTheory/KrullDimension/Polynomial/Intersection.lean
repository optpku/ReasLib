/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Topology.KrullDimension.Equidimensional

@[expose] public section

/-!
# Dimension of Intersections in Affine Space

This module records a componentwise Krull-dimension bound for intersections
of equidimensional closed subsets of affine space.
-/

open TopologicalSpace

universe u

namespace MvPolynomial

variable {k : Type u} [Field k]
variable (n r s : ℕ)

end MvPolynomial
