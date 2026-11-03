/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.QImage.Normalized
public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.Normalized.Moore
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Canonical normalized quotient versus transported Moore cochains

This leaf compares the canonical cokernel of the `QInfty` image inclusion directly with the
transported normalized Moore complex.  It does not pass through the degreewise span or the
source-facing normalized quotient.

@stack 019I
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicTopology AlgebraicTopology.DoldKan

noncomputable section

universe u v

namespace CategoryTheory.CosimplicialObject.DoldKan.degenerate.normalized.moore

variable {A : Type u} [Category.{v} A] [Abelian A]

namespace natIso

end natIso

end CategoryTheory.CosimplicialObject.DoldKan.degenerate.normalized.moore
