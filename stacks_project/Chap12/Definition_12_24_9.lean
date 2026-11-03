/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.Convergence
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (K : FilteredComplex C) (E : CohomologicalSpectralSequence C 0)

/- Definition 12.24.9 (1) [012U]: weak convergence asks that the subquotient identification of
`gr^p H^n(K)` inside `E_∞^{p,n-p}` from Lemma 12.24.8 be an equality, i.e. that the eventual
representatives `Z_∞`, `B_∞` agree with the intrinsic cycles and boundaries. -/

#check @FilteredComplex.Cohomology.Convergence.LimitRepresentatives

/- Definition 12.24.9 (2) [012U]: abutment adds separatedness and exhaustiveness of the induced
cohomology filtration. -/

/- Definition 12.24.9 (3) [012U]: convergence adds regularity and completeness. -/

/- The completeness component is canonically owned by the quotient tower of a decreasing
filtration. -/

/- Completeness of all induced cohomology filtrations. -/

