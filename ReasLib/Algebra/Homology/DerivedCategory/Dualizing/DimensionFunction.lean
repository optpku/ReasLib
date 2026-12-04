/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.NormalizationDegree
public import ReasLib.Topology.Specialization.Dimension

/-!
# Dimension functions and dualizing complexes

This module brings together the topology of the prime spectrum, the dualizing complex
interface, and dimension functions on specialization orders. A dimension function takes
integer values, decreases strictly under proper specialization, and drops by one under
immediate specialization.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.IsDualizingComplex

end CategoryTheory.DerivedCategory.IsDualizingComplex
