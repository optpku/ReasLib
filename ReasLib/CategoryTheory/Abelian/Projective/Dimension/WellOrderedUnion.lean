/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Module.Submodule.SuccessiveQuotient

/-!
# Projective dimension and well-ordered submodule unions

This leaf owns the module-theoretic union principle.  The filtration is represented directly by
an increasing family of submodules; ordinal reindexing and free-cover choices belong to a proof,
not to the public interface.
-/

@[expose] public section

universe u v w

open CategoryTheory

namespace HasProjectiveDimensionLE

variable {R : Type u} [Ring R]
variable {ι : Type w} [LinearOrder ι] [IsWellOrder ι (· < ·)]
variable {M : Type v} [AddCommGroup M] [Module R M]

end HasProjectiveDimensionLE
