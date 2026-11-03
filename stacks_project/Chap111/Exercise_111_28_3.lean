/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.MvPolynomial.DoubleLine
public import ReasLib.RingTheory.MvPolynomial.LineWithEmbeddedPoint
import StacksCheckRecall

/-!
# Exercise 111.28.3

Cohen-Macaulay rings of dimension 1, Part II: two local examples in the
affine plane, localized at the origin `(x, y)`.
-/

@[expose] public section

noncomputable section

universe u

open IsLocalRing

/- Exercise 111.28.3 (1): the local ring `A` at `(x, y)` of `k[x, y] ⧸ (x ^ 2, x * y)` has Krull dimension `1`. -/

/- Exercise 111.28.3 (2): every element of the maximal ideal `m ⊂ A` of the local ring is a zerodivisor. -/

/- Exercise 111.28.3 (3): the image `yParam` of `y` lies in the maximal ideal of the local ring, and the quotient by `yParam` has Krull dimension `0`. -/

/- Exercise 111.28.3 (4): the image `yParam` of `y` in the local ring at `(x, y)` of `k[x, y] ⧸ (x ^ 2)` is a nonzerodivisor in the maximal ideal. -/

