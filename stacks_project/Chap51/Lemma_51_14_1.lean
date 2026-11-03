/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.SupportedOn.DerivedFiniteness
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.ModuleCat.SupportedOn
open DerivedCategory.Plus.CohomologyIn
open scoped DerivedCategory.CohomologyIn

universe u

/- Lemma 51.14.1 (1): for a specialization-stable subset `T` of `Spec(A)`, supported
cohomology of a bounded-below coherent complex is finite through degree `n` exactly when
one ideal whose zero locus lies in `T` annihilates every such degree. -/

/- Lemma 51.14.1 (2): for support `V(I)`, supported cohomology of a bounded-below
coherent complex is finite through degree `n` exactly when one power of `I` annihilates
every such degree. -/

