/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiFinite.Fpqc
import StacksCheckRecall

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicSpace

variable (S : Scheme.{u})

/- Lemma 74.11.24 (1): the property `P(f)` given by “`f` is locally quasi-finite”
is fpqc local on the base. -/

/- Lemma 74.11.24 (2): the property `P(f)` given by “`f` is quasi-finite” is
fpqc local on the base. -/

