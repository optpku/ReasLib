/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.LinearAlgebra.Matrix.ScalarInverse
public import ReasLib.LinearAlgebra.LinearMap.ScalarInverse
import StacksCheckRecall

/-!
The algebra below applies on finite locally free trivializations of the crystal
in Definition 60.26.2. A bounded rank permits one exponent across all such
trivializations, without requiring a global basis. No finite locally free
realization is asserted for an arbitrary categorical `FrobeniusCrystal`.

The unexplained `det(M)` in the source calculation is read as `det(K)`,
consistent with the determinant product identity.
-/

universe u v w x

/- Remark 60.26.3 (1): the determinant product of a scalar inverse pair. -/

/- Remark 60.26.3 (2): the explicit rescaled matrix is a two-sided scalar inverse. -/

/- Remark 60.26.3 (3): one power annihilates the actual kernel and cokernel. -/

/- Remark 60.26.3 (4): every prescribed sufficiently large exponent rescales the
reverse map to satisfy both composition identities. -/

/- Remark 60.26.3 (5): a common rank bound permits the same explicit rescaling
on all local trivializations, with varying rings and ranks. -/

/- Remark 60.26.3 (6): a single exponent annihilates every local kernel and
cokernel in a bounded-rank family. -/

