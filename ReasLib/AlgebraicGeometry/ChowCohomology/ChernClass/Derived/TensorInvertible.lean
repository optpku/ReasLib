/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.ConstantRank
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.TensorInvertible
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Derived.EnvelopeDescent
public import Mathlib.RingTheory.Binomial

/-!
# Imports for derived Chern classes and tensoring by line bundles

This module re-exports the derived constant-rank module, the module on
derived tensor products with invertible sheaves, and the envelope
descent module for derived Chern classes. It also re-exports the
binomial ring API for binomial coefficients.
-/

@[expose] public section

open CategoryTheory
open scoped BigOperators DirectSum CategoryTheory.DerivedCategory.DerivedTensor

noncomputable section

universe u

namespace AlgebraicGeometry

open RingedSpace
open ModuleDerived

namespace ChernClass.Derived

namespace IsDefined

end IsDefined

end ChernClass.Derived
end AlgebraicGeometry
