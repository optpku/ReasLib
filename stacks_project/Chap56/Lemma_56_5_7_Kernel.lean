/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.FourierMukai.ExactKernel
public import stacks_project.Chap56.«56_5_1_1_FourierMukai»
public import stacks_project.Chap56.Lemma_56_5_5
public import stacks_project.Chap56.Lemma_56_5_7_ExactAdmissible

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.ObjectProperty
open AlgebraicGeometry
open AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.QCoh

variable {R : Type u} [CommRing R] {X Y : Scheme.{u}}
variable (x : X ⟶ Spec (CommRingCat.of R)) (y : Y ⟶ Spec (CommRingCat.of R))
variable [HasInjectiveResolutions (Limits.pullback x y).Modules]

/- The exact-kernel API is owned by the quasicoherent Fourier--Mukai library. -/

end AlgebraicGeometry.Scheme.QCoh
