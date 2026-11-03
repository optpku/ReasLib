/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.VirtualNormalBundle.Pullback

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

/- Lemma 42.54.1: a virtual normal bundle pulls back through a cartesian square of closed
immersions; the construction only uses the induced immersion structures. -/

