/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Tilde.Monoidal
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry

/- Lemma 26.7.2 (1): affine tilde sheafification is compatible with tensor products. -/

/- Lemma 26.7.2 (2): affine tilde sheafification is compatible with tensor powers. -/

/- Lemma 26.7.2 (3): affine tilde sheafification is compatible with symmetric powers; its
canonical comparison is invertible. -/

/- Lemma 26.7.2 (4): affine tilde sheafification is compatible with exterior powers; its
canonical comparison is invertible. -/

/- Lemma 26.7.2 (5): affine tilde sheafification commutes with internal Hom from a finitely
presented module; the canonical comparison is invertible. -/

/- The forward comparison maps and certificate-gated inverse bridges are the lower reusable layer;
downstream callers pass an explicit `IsIso` certificate when they need inverse data. -/
#check tilde.Unit.comparison

