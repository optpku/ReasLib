/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.GradedAlgebra.Irrelevant.Hilbert
import StacksCheckRecall

@[expose] public section

/-!
# The Irrelevant Point of a Standard Graded Algebra

Lemma 10.117.1, tag `00P6`, is maintained by the reusable irrelevant-ideal,
local-dimension, and Hilbert--Samuel APIs in `ReasLib`.

@stack 00P6
-/

/- Lemma 10.117.1 (1): the irrelevant ideal is maximal when the degree-zero
piece is identified with the base field. -/

/- Lemma 10.117.1 (2): minimal primes are homogeneous and lie below the
irrelevant ideal. -/

/- Lemma 10.117.1 (3): the global dimension is both one more than the degree
of the graded Hilbert polynomial and the local topological dimension at the
irrelevant point. -/

/- The same dimension is the Krull dimension of the irrelevant local ring. -/

/- Lemma 10.117.1 (4): the Hilbert--Samuel function of the irrelevant local
ring agrees with the finite-dimensional graded Hilbert function. -/

/- The reusable comparison is valid first at the cardinal-rank level. -/

