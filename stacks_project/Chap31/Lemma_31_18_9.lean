/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Relative.FiberCriterion
import StacksCheckRecall

/-!
# Lemma 31.18.9

Fiber criteria for relative effective Cartier divisors.

@stack 062Y
-/

@[expose] public section

open CategoryTheory

universe u

/- Lemma 31.18.9 (1): a Cartier divisor in one fiber extends locally to a relative effective
Cartier divisor containing the given closed subscheme and having the same fiber. -/

/- Lemma 31.18.9 (2): finite presentation and flatness of the closed subscheme at the point
allow the local relative effective Cartier divisor to equal the closed subscheme. -/

/- Lemma 31.18.9 (3): if the closed subscheme is locally principal near the point, the local
relative effective Cartier divisor can equal it. -/

/- Lemma 31.18.9 (4): a flat locally finitely presented closed subscheme whose fibers are
effective Cartier divisors is a relative effective Cartier divisor. -/

/- Lemma 31.18.9 (5): a locally principal closed subscheme whose fibers are effective Cartier
divisors is a relative effective Cartier divisor. -/

