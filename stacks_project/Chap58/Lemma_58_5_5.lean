/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap58.Lemma_58_5_5_Fiber
public import Mathlib.CategoryTheory.Galois.Basic
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.Galois
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open CategoryTheory.PreGaloisCategory

universe u

/- Lemma 58.5.5: the specified geometric-fiber functor over a connected scheme
defines a Galois category. -/

