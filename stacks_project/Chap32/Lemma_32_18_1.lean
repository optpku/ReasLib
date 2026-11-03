/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Limit.RelativeDimension
import StacksCheckRecall

open CategoryTheory Limits AlgebraicGeometry

universe u

/- Lemma 32.18.1: for a directed inverse system of finite-type morphisms of schemes with affine
base transitions, quasi-compact and quasi-separated bases, and closed-immersion comparison maps,
a fibre-dimension bound for the induced limit morphism holds at some finite stage. -/

