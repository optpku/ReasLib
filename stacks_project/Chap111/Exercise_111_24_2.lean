/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Ideal.GoingUpDown.Polynomial
public import ReasLib.RingTheory.Ideal.GoingUpDown.Localization
public import ReasLib.RingTheory.Ideal.GoingUpDown.Parabola
public import ReasLib.RingTheory.Ideal.GoingUpDown.SplitLine
import StacksCheckRecall
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

noncomputable section

open PrimeSpectrum Polynomial Localization
open scoped Polynomial.Bivariate

universe u

/- Exercise 111.24.2 (1): going up holds for `k → k[X]`, i.e. `Spec(k[X]) → Spec(k)` is a
specializing map. -/

/- Exercise 111.24.2 (2): going down holds for `k → k[X]`. -/

/- Exercise 111.24.2 (3): going up fails for `k[X] → k[X][Y]`. -/

/- Exercise 111.24.2 (4): going down holds for `k[X] → k[X][Y]`. -/

/- Exercise 111.24.2 (5): going up fails for `ℤ → Away (11 : ℤ)`. -/

/- Exercise 111.24.2 (6): going down holds for `ℤ → Away (11 : ℤ)`. -/

/- Exercise 111.24.2 (7): going up holds for
`algebraMap (MvPolynomial (Fin 2) k) (parabolaAdjoin k)`. -/

/- Exercise 111.24.2 (8): going down fails for
`algebraMap (MvPolynomial (Fin 2) k) (parabolaAdjoin k)`. -/

/- Exercise 111.24.2 (9): going up holds for `ℤ → Away (⟨2, 1⟩ : GaussianInt)`. -/

/- Exercise 111.24.2 (10): going down holds for `ℤ → Away (⟨2, 1⟩ : GaussianInt)`. -/

/- Exercise 111.24.2 (11): going up fails for `ℤ → Away (⟨14, 7⟩ : GaussianInt)`. -/

/- Exercise 111.24.2 (12): going down holds for `ℤ → Away (⟨14, 7⟩ : GaussianInt)`. -/

/- Exercise 111.24.2 (13): going up fails for `algebraMap k[X] (splitLineAway k)`. -/

/- Exercise 111.24.2 (14): going down holds for `algebraMap k[X] (splitLineAway k)`. -/

