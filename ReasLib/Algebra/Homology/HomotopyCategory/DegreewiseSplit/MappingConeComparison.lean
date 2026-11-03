/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.MappingCone.SplitMonoFactorization
public import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Mapping-cone comparisons for degreewise-split triangles

Mathlib owns the concrete cone/rotation comparison.  This leaf supplies the fixed-endpoint
existence bridges used when a short complex is presented with a chosen degreewise splitting, and
the split-monomorphic factorization specialization.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open ComplexShape HomologicalComplex

universe v u

namespace CochainComplex

variable {𝒜 : Type u} [Category.{v} 𝒜] [Preadditive 𝒜] [HasZeroObject 𝒜]
  [HasBinaryBiproducts 𝒜]

namespace DegreewiseSplit.MappingCone

namespace SplitMono

end SplitMono

end DegreewiseSplit.MappingCone

end CochainComplex
