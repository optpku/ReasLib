/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Model.RHom.Cohomology
import StacksCheckRecall

/-!
# Cohomology of derived Hom

The canonical `RHom` cohomology comparison is owned by `ReasLib`; this chapter file records the
source equation without rebuilding tensor models, adjunctions, or comparison morphisms.

@stack 0A64
-/

@[expose] public section

/- Equation 15.74.0.2: degree-`n` cohomology of `RHom_R(L, M)` is naturally equivalent to
`Hom_{D(R)}(L, M[n])`. -/

/- The functor-level isomorphism records simultaneous naturality in both arguments. -/

