/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.RankOneReflexive.Section.Affine
import StacksCheckRecall

/-!
# Remark 31.29.5

Support and colimit descriptions for a rank-one reflexive section in the affine setting.

@stack 0EBQ
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

/- Remark 31.29.5 (1): For a nonzero section of a finite rank-one reflexive module over a
Noetherian normal domain, the open where the section trivializes the module is the complement
of the zero loci of the height-one primes in the support of its cokernel. -/

/- Remark 31.29.5 (2): In the same setting, the global sections of the structure sheaf on the
trivialization open are the colimit of the reflexive tensor powers of the module. -/

