/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.CotangentComplex.TensorProduct
import StacksCheckRecall

open Algebra.CotangentComplex CategoryTheory CategoryTheory.Pretriangulated
open scoped TensorProduct

universe u

/- 92.15.0.1: the canonical cotangent transitivity triangles through the two
factors of a tensor product form the middle row and column of a commuting
diagram. The cone of the sum of their first maps completes both outer lines
to distinguished triangles. -/

