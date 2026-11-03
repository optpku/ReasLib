/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialSet.OpenHypercovering.Restriction
import StacksCheckRecall

@[expose] public section

/-!
This remark is a source-facing check of the reusable simplicial open-hypercovering API.
-/

/- Remark 25.11.1 [stacks 01H5], empty-intersection clause: an empty matching family is
permitted when the finite intersection to be covered is empty. -/

/- Conversely, an empty matching family in a hypercovering forces the prescribed intersection
to be empty. -/

/- Remark 25.11.1 [stacks 01H5], nonempty-index sub-simplicial set. -/

/- Remark 25.11.1 [stacks 01H5], explicit refinement to the nonempty indices. -/

/- The refinement map is the canonical subfunctor inclusion. -/

/- Every open in the restricted hypercovering is nonempty. -/

