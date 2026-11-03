/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.Module.SpectralSequence

@[expose] public section

universe u

open CategoryTheory Opposite AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Simplicial
open Functor
open scoped Simplicial

/- Lemma 85.34.6: An fppf hypercovering of an algebraic space gives a canonical
spectral sequence with first page H^q_étale(U_p, F_p), converging to
H^{p+q}_étale(X, F), for every quasi-coherent module F. -/

