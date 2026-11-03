/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.EulerCharacteristic.MultiTwist
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

/-
Lemma 33.45.1: for a proper scheme over a field, a coherent module, and a finite family of
invertible modules, the Euler characteristic of every integral multi-twist is a numerical
polynomial whose total degree is at most the dimension of the module's support.
-/

