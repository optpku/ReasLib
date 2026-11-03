/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap52.Proposition_52_12_3
public import stacks_project.Chap52.Lemma_52_15_2
public import stacks_project.Chap52.«52_8_0_1_AssociatedSubset»
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import ReasLib.RingTheory.Ideal.Localization
public import ReasLib.AlgebraicGeometry.Scheme.AffineAlgebraization.AssociatedPrimeCompletion
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules

noncomputable section

universe u

/- Lemma 52.15.7 -/

