/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.FormalSystem.Algebraization

@[expose] public section

open CategoryTheory

noncomputable section

universe u

/- Theorem 38.28.9 (Grothendieck Existence Theorem): a proper flat formal system of
modules comes from a finitely presented module on the limit scheme that is flat with proper
support over the limit base, compatibly with every finite stage. -/

