/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Dimension.Zero
import StacksCheckRecall

@[expose] public section

universe u

/-
Lemma 28.10.6: Let `X` be a scheme of dimension zero. Then quasi-separatedness, separatedness,
Hausdorffness, and closedness of every affine open are equivalent. In this case the connected
components of `X` are points and every quasi-compact open of `X` is affine. In particular, a
quasi-compact `X` is affine.
-/

