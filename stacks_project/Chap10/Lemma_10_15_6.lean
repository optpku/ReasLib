/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.LinearAlgebra.Matrix.Adjugate.RowPartition
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 10.15.6

@stack 080R

The row-partition and adjugate identities are recalled directly from their matrix owner, which is
generic in the row index types and therefore subsumes the source's `Fin` specialization.
-/

/- The lower block entries are determinants of the corresponding row-replacement matrices. -/

/- Lemma 10.15.6: multiplying by the adjugate of the top square block gives the displayed block
matrix. -/

end
