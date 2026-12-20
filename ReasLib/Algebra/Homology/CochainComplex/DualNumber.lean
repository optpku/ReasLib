/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Homology.Double
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.Algebra.Homology.Linear
public import Mathlib.Algebra.Homology.Single
public import ReasLib.Algebra.Category.ModuleCat.DualNumber.Epsilon

/-!
# Cochain complexes over the dual numbers

The regular dual-number module in degrees 1 and 0, the two-term complex with epsilon
differential, and their canonical inclusion, projection, and homotopy.
-/

@[expose] public section

open scoped DualNumber
open CategoryTheory CategoryTheory.Limits HomologicalComplex HomotopyCategory ComplexShape
open ModuleCat.DualNumber

universe u

namespace CochainComplex.DualNumber

noncomputable section

variable (k : Type u) [Field k]

/-- The cochain complex over `k[ε]` with the regular module concentrated in degree 1. -/
def columnA : CochainComplex (ModuleCat (k[ε])) ℤ :=
  (single (ModuleCat (k[ε])) (up ℤ) 1).obj (ModuleCat.of (k[ε]) (k[ε]))

/-- The canonical identification of `columnA` in degree 1 with the regular dual-number
module. -/
def columnA_X_one : (columnA k).X 1 ≅ ModuleCat.of (k[ε]) (k[ε]) :=
  singleObjXSelf (up ℤ) 1 (ModuleCat.of (k[ε]) (k[ε]))

/-- The two-term cochain complex over `k[ε]` with the regular module in degrees 0 and 1
and differential given by multiplication by `ε`. -/
def columnB : CochainComplex (ModuleCat (k[ε])) ℤ :=
  double (epsEnd (ModuleCat.of (k[ε]) (k[ε]))) (up_mk (0 : ℤ) 1 rfl)

/-- The canonical identification of `columnB` in degree 0 with the regular dual-number
module. -/
def columnB_X_zero : (columnB k).X 0 ≅ ModuleCat.of (k[ε]) (k[ε]) :=
  doubleXIso₀ (epsEnd (ModuleCat.of (k[ε]) (k[ε]))) (up_mk (0 : ℤ) 1 rfl)

/-- The canonical identification of `columnB` in degree 1 with the regular dual-number
module. -/
def columnB_X_one : (columnB k).X 1 ≅ ModuleCat.of (k[ε]) (k[ε]) :=
  doubleXIso₁ (epsEnd (ModuleCat.of (k[ε]) (k[ε]))) (up_mk (0 : ℤ) 1 rfl) zero_ne_one

/-- The cochain complex over `k[ε]` with the regular module concentrated in degree 0. -/
def columnC : CochainComplex (ModuleCat (k[ε])) ℤ :=
  (single (ModuleCat (k[ε])) (up ℤ) 0).obj (ModuleCat.of (k[ε]) (k[ε]))

/-- The canonical identification of `columnC` in degree 0 with the regular dual-number
module. -/
def columnC_X_zero : (columnC k).X 0 ≅ ModuleCat.of (k[ε]) (k[ε]) :=
  singleObjXSelf (up ℤ) 0 (ModuleCat.of (k[ε]) (k[ε]))

/-- The endomorphism of `columnA` induced by multiplication by `1 + ε`. -/
def oneAddEps : columnA k ⟶ columnA k :=
  (single (ModuleCat (k[ε])) (up ℤ) 1).map
    (𝟙 (ModuleCat.of (k[ε]) (k[ε])) + epsEnd (ModuleCat.of (k[ε]) (k[ε])))

/-- The homotopy operator with sole nonzero coordinate the identity `A^1 ⟶ B^0`. -/
def leftHomotopyHom (i j : ℤ) : (columnA k).X i ⟶ (columnB k).X j :=
  if h : i = 1 ∧ j = 0 then
    eqToHom (congrArg (fun n ↦ (columnA k).X n) h.1) ≫
      (columnA_X_one k).hom ≫ (columnB_X_zero k).inv ≫
        eqToHom (congrArg (fun n ↦ (columnB k).X n) h.2.symm)
  else 0

end

end CochainComplex.DualNumber
