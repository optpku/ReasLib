/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap59.Lemma_59_83_7
public import Mathlib.AlgebraicGeometry.Properties
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Curve.ReducedExtensionByZero
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme

universe u

/- Lemma 59.83.8. On a reduced separated finite-type scheme of dimension at most
one over an algebraically closed field, extension by zero of constant prime cyclic
coefficients along any open immersion satisfies statements (1)–(8). -/

