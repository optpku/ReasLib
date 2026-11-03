/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.LinearAlgebra.FiniteDimensional.Field
import ReasLib.RingTheory.Jacobson.FiniteType
import ReasLib.RingTheory.PowerSeries.NonFiniteType
import Mathlib.Data.Complex.Basic
import StacksCheckRecall

@[expose] public section

universe u v

/- Exercise 111.16.3 (1): if `R` is a domain and a finite-dimensional algebra over a field `k`,
then `R` is a field. -/

/- Exercise 111.16.3 (2): in a finitely generated algebra over a field, a non-nilpotent element
misses some maximal ideal. -/

/- The formal power series ring `PowerSeries k` is not of finite type as a `k`-algebra. -/

/- The indeterminate `X` is not nilpotent in `PowerSeries k`. -/

/- Exercise 111.16.3 (3): the conclusion of Exercise 111.16.3 (2) fails for `PowerSeries k`,
which is not of finite type over the field `k`: every maximal ideal contains `X`. -/

/- Exercise 111.16.3 (4): every radical ideal of `MvPolynomial (Fin n) ℂ` equals the intersection
of the maximal ideals containing it, recorded as `I.jacobson`. -/

