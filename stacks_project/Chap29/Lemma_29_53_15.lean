/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Normalization.Nagata

open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

/- Lemma 29.53.15: let `f : X ⟶ S` be a finite-type morphism with Nagata target `S` and
reduced source `X`. Then the relative normalization morphism `f.fromNormalization` is finite. -/

