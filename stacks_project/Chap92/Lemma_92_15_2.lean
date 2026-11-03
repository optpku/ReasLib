/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.CotangentComplex.TensorProduct.Homology
import StacksCheckRecall

/-!
# Homology of the tensor-product cone

Lemma 92.15.2 records the homology of the object `E` of (92.15.0.1): it vanishes
in cohomological degrees `i ≥ -1`, and `H^{-2}(E)` is `Tor_1^R(A, B)` as a module
over `A ⊗[R] B`.
-/

@[expose] public section

open Algebra.CotangentComplex
open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.ModuleCat.Tor
open scoped TensorProduct

universe u

/- Lemma 92.15.2 (1): for a ring `R` and `R`-algebras `A`, `B`, the object `E` of
(92.15.0.1) satisfies `H^i(E) = 0` for every cohomological degree `i ≥ -1`. -/

/- Lemma 92.15.2 (2): for a ring `R` and `R`-algebras `A`, `B`, the object `E` of
(92.15.0.1) satisfies `H^{-2}(E) = Tor_1^R(A, B)` as modules over `A ⊗[R] B`. -/

