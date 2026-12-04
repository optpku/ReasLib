/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import ReasLib.AlgebraicGeometry.Scheme.Module.Descent.Fpqc
public import ReasLib.AlgebraicGeometry.Scheme.Module.Descent.GaloisCover

/-!
# FPQC descent inputs for Galois covers

This module re-exports FPQC descent for quasicoherent modules and the
Galois-cover interface, together with finiteness and étaleness for
scheme morphisms.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme.QCoh.GaloisDescent

variable {G : Type v} [Group G] [Finite G] {X Y : Scheme.{u}} (p : X ⟶ Y)
variable (rho : Gᵐᵒᵖ →* Aut (Over.mk p : Over Y))

end AlgebraicGeometry.Scheme.QCoh.GaloisDescent
