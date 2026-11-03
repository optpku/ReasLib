/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.RelativeDualizing.Invertible
public import ReasLib.AlgebraicGeometry.Scheme.Module.RelativeDualizing.Invertible
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry Algebra.DualModule

universe u

/- Lemma 49.10.2 (1): for a quasi-finite flat homomorphism of Noetherian rings,
the relative dualizing module is invertible if and only if the relative dualizing module
of every residue-field fibre is invertible. -/

/- Lemma 49.10.2 (2): for a quasi-finite flat morphism of Noetherian schemes,
the relative dualizing sheaf is invertible if and only if its pullback to every fibre is
invertible. -/

