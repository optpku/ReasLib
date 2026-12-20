/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import ReasLib.Algebra.Homology.CochainComplex.Cokernel
public import ReasLib.Algebra.Homology.CochainComplex.Cokernel.Opcycles
public import ReasLib.Algebra.Homology.HomologicalComplex.Restriction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Differential cokernels under restriction of scalars

Restriction of scalars is exact, so restricting an incoming differential cokernel agrees with
taking the incoming differential cokernel after termwise restriction.  This leaf exposes the
canonical comparison needed by relative flatness arguments.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v

namespace CochainComplex.DifferentialCokernel

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A]

/-- Stacks `03B8`: restriction of scalars commutes with the cokernel of an incoming cochain differential. -/
@[stacks 03B8 "restriction preserves differential cokernels", stacks 08G0]
noncomputable def restrictScalarsIso
    (σ : R →+* A) (E : CochainComplex (ModuleCat A) ℤ) (n : ℤ) :
    (ModuleCat.restrictScalars σ).obj (E.differentialCokernel n) ≅
      CochainComplex.differentialCokernel (E.restrictScalarsAlong σ) n :=
  PreservesCokernel.iso (ModuleCat.restrictScalars σ) (E.d (n - 1) n)

/-- Stacks `03B8`: restriction of scalars commutes with the canonical opcycles object. -/
@[stacks 03B8 "restriction preserves opcycles"]
noncomputable def restrictScalarsOpcyclesIso
    (σ : R →+* A) (E : CochainComplex (ModuleCat A) ℤ) (n : ℤ) :
    (ModuleCat.restrictScalars σ).obj (E.opcycles n) ≅
      (E.restrictScalarsAlong σ).opcycles n :=
  (ModuleCat.restrictScalars σ).mapIso (E.opcyclesIsoCokernel n) ≪≫
    restrictScalarsIso σ E n ≪≫
      (CochainComplex.opcyclesIsoCokernel (E.restrictScalarsAlong σ) n).symm

end CochainComplex.DifferentialCokernel
