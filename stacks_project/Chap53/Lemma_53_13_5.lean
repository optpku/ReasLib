/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Curve.PurelyInseparable.Genus
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open Scheme.Hom

universe u

/- Lemma 53.13.5 (1): for a nonconstant morphism of proper nonsingular curves over a
field of characteristic `p > 0`, with smooth source, constant global functions on `X`, and
purely inseparable induced function-field extension, the target is smooth. -/

/- Lemma 53.13.5 (2): under the same hypotheses, the canonical map from `k` to the
global functions on `Y` is bijective. -/

/- Lemma 53.13.5 (3): under the same hypotheses, the genus of `Y` equals the genus of `X`,
using the canonical dimension-one and global-sections proofs. -/

