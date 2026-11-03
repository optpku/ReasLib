/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.PrincipalTorsion
import StacksCheckRecall

@[expose] public section

open CategoryTheory Opposite
open AlgebraicGeometry

universe u

/- Lemma 52.3.1: for a scheme `X`, a global section `f`, and an inverse system `F`
whose positive stages are quasi-coherent, the stepwise short exact, power short exact,
divisible power-kernel, and torsion-free power-quotient conditions are equivalent. -/

