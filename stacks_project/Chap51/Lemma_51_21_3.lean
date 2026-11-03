/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Blowup.Cohomology.Derived
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open Scheme.Modules

noncomputable section

universe u

/- Lemma 51.21.3: derived global sections of the twisted derived pullback of any module
on a Noetherian affine blowup are its derived tensor product with the ideal power,
above a cutoff identifying twist cohomology with ideal powers. -/

