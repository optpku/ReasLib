/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Coextension.InvertibleKernel
import StacksCheckRecall

open CategoryTheory

universe u

/- Lemma 47.13.10: for a surjective map `R ⟶ A` with invertible kernel, derived
coextension is represented by tensoring with the inverse of the base-changed kernel,
shifted by `-1`. -/

/- Objectwise form of the derived coextension--tensor identification. -/

