/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.Computation
public import ReasLib.CategoryTheory.Filtration.Complex.Finite
public import ReasLib.CategoryTheory.Filtration.Strict.FiniteKernelCokernel
public import ReasLib.CategoryTheory.Filtration.KernelCokernel.Universal
public import ReasLib.CategoryTheory.Filtration.ZeroObject
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Lower Truncation of Filtered Complexes

This file constructs the filtered analogue of good lower truncation.  At the cutoff it uses the
canonical filtered cokernel, so the object, differential, projection, and descent map are genuine
data.  Finiteness, support, and associated-graded quasi-isomorphism are exposed separately.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory ZeroObject

noncomputable section

universe v u

namespace CategoryTheory.FilteredComplex

open DecreasingFilteredObject

variable {A : Type u} [Category.{v} A] [Abelian A]

namespace TruncGE

end TruncGE

namespace TruncGE

end TruncGE

namespace TruncGE

end TruncGE

end CategoryTheory.FilteredComplex
