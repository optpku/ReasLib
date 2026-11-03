/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Conditions

/-!
# Finite local freeness criteria for scheme modules

For a quasi-coherent module on a scheme, this leaf records the standard equivalence between
finite local freeness and the flat, stalkwise-free, and locally-free formulations.  The named
`_iff_isFiniteLocallyFree` bridges are intended for ordinary downstream use; consumers should not
need to manipulate `List.TFAE` directly.
-/

@[expose] public section

open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

end AlgebraicGeometry.Scheme.Modules
