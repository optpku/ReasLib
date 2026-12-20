/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Exact
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# Derived availability for flat scalar extension

Flat extension is exact in arbitrary module carrier universes. Its native localization functor
and the actual lift of natural transformations provide the left-derived universal witness,
without a smallness premise or a chosen resolution.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape

noncomputable section

universe uR uS v

namespace CategoryTheory.ModuleCat.DerivedExtension.Flat

section Availability

variable {R : Type uR} {S : Type uS} [CommRing R] [CommRing S]

/-- Flat tensor extension preserves exact short complexes at arbitrary carrier universes. -/
private theorem extendScalars_map_exact (σ : R →+* S) (hσ : σ.Flat)
    (C : ShortComplex (ModuleCat.{v} R)) (hC : C.Exact) :
    (C.map (ModuleCat.extendScalars.{uR, uS, v} σ)).Exact := by
  algebraize [σ]
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hC ⊢
  exact Module.Flat.lTensor_exact S hC

/-- Exactness uses the native tensor exactness theorem and does not require small free modules. -/
private theorem extendScalars_exact (σ : R →+* S) (hσ : σ.Flat) :
    exactFunctor (ModuleCat.{v} R) (ModuleCat.{max uS v} S)
      (ModuleCat.extendScalars.{uR, uS, v} σ) :=
  ((Functor.exact_tfae (ModuleCat.extendScalars.{uR, uS, v} σ)).out 2 4).mp
    (extendScalars_map_exact σ hσ)

end Availability

end CategoryTheory.ModuleCat.DerivedExtension.Flat
