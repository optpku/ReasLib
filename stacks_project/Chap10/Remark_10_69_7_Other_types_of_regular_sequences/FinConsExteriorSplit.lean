/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap10.Remark_10_69_7_Other_types_of_regular_sequences.HeadTailExactness
public import Mathlib.LinearAlgebra.TensorProduct.Prod
import StacksCheckRecall

/-!
# Remark 10.69.7 (Other types of regular sequences)

This support file records the concrete finite-index and Koszul-term data used by the
source-facing recall.  The combinatorial and exactness laws remain statement-stage declarations;
the noncomputable equivalences themselves are retained as explicit data.

@stack 061T
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open Set
open scoped Pointwise TensorProduct

namespace RingTheory.Sequence

variable {R : Type u} [CommRing R]

/- The source-faithful combinatorics is cleaner on ordered embeddings than on subsets: an
embedding into `Fin (m + 2)` either misses `0` entirely or hits it at the unique first position. -/

/- The next helper is the remaining combinatorial object from the source proof: positive-degree
subsets of `Fin (m + 2)` should split according to whether they contain the head index `0`. -/

/- Remark 10.69.7 (Other types of regular sequences), tag `061T`: finite-index split support. -/

end RingTheory.Sequence
