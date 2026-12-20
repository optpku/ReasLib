/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Homology.Single
public import ReasLib.Algebra.Homology.DifferentialGradedModule.PontryaginDual.Right
public import ReasLib.Algebra.Homology.DifferentialGradedModule.TensorProduct

/-!
# Tensor characters of differential graded modules

This file realizes the middle term in the tensor-character adjunction.  The coefficient
`ℚ/ℤ` is the cochain complex concentrated in degree zero, so maps into it are literal morphisms
in `CochainComplex (ModuleCat ℤ) ℤ`.  The resulting equivalences separate the universal property
of the relative tensor product from the character-dual model.
-/

@[expose] public section

noncomputable section

universe s v w x

open CategoryTheory
open ComplexShape

namespace DifferentialGradedModule.TensorCharacter

variable {A : CochainDGAlgebra.{0, x} ℤ}

/-- The character group `ℚ/ℤ`, regarded as a `ℤ`-module in the universe of a tensor complex. -/
abbrev coefficient : ModuleCat.{s} ℤ :=
  (ModuleCat.uliftFunctor.{s, 0} ℤ).obj
    (ModuleCat.of ℤ (AddCircle (1 : ℚ)))

/-- The coefficient complex `ℚ/ℤ[0]` representing characters of cochain complexes. -/
@[stacks 09K3 "character coefficient complex"]
abbrev complex : CochainComplex (ModuleCat.{s} ℤ) ℤ :=
  (HomologicalComplex.single (ModuleCat.{s} ℤ) (up ℤ) 0).obj coefficient

/-- Complementary homogeneous degrees sum to zero. -/
theorem complementaryDegree (p : ℤ) : p + -p = 0 := by omega

/-- Recover the complementary degree from a total-degree-zero decomposition. -/
theorem rightDegree {p q : ℤ} (h : p + q = 0) : q = -p := by omega

private theorem intLinear_of_add
    {X : Type v} {Y : Type w} [AddCommGroup X] [AddCommGroup Y]
    (hX : Module ℤ X) (hY : Module ℤ Y) (f : X → Y)
    (hf : ∀ a b, f (a + b) = f a + f b) (r : ℤ) (x : X) :
    f (hX.smul r x) = hY.smul r (f x) := by
  rw [int_smul_eq_zsmul hX, int_smul_eq_zsmul hY]
  exact (AddMonoidHom.mk' f hf).map_zsmul r x

private theorem apply_cast {I : Type*} {F : I → Type v} {G : I → Type w}
    (f : ∀ i, F i → G i) {i j : I} (h : i = j) (z : F i) :
    f j (cast (congrArg F h) z) = cast (congrArg G h) (f i z) := by
  subst j
  rfl

private theorem single_cast_inv {n : ℤ} (h : n = 0) (z : coefficient.{s}) :
    cast (congrArg (fun j : ℤ ↦ (complex.{s}.X j : Type s)) h)
      ((HomologicalComplex.singleObjXIsoOfEq (up ℤ) 0 coefficient.{s} n h).inv z) =
        z := by
  subst n
  rfl

private theorem cast_comp {F : ℤ → Type s} {i j k : ℤ}
    (h : i = j) (h' : j = k) (z : F i) :
    cast (congrArg F h') (cast (congrArg F h) z) =
      cast (congrArg F (h.trans h')) z := by
  subst j
  subst k
  rfl

private theorem castLinearMap_apply {U : ModuleCat.{v} ℤ} {V V' : ModuleCat.{w} ℤ}
    (h : V = V') (f : U →ₗ[ℤ] V) (z : U) :
    ModuleCat.castLinearMap h f z =
      cast (congrArg (fun X : ModuleCat.{w} ℤ ↦ (X : Type w)) h) (f z) := by
  cases h
  rfl

private theorem cast_add {F : ℤ → ModuleCat.{s} ℤ} {i j : ℤ}
    (h : i = j) (x y : F i) :
    cast (congrArg (fun n : ℤ ↦ (F n : Type s)) h) (x + y) =
      cast (congrArg (fun n : ℤ ↦ (F n : Type s)) h) x +
        cast (congrArg (fun n : ℤ ↦ (F n : Type s)) h) y := by
  subst j
  rfl

private theorem cast_zero {F : ℤ → ModuleCat.{s} ℤ} {i j : ℤ} (h : i = j) :
    cast (congrArg (fun n : ℤ ↦ (F n : Type s)) h) (0 : F i) = (0 : F j) := by
  subst j
  rfl

private theorem cast_smul {F : ℤ → ModuleCat.{s} ℤ} {i j : ℤ}
    (h : i = j) (r : ℤ) (z : F i) :
    cast (congrArg (fun n : ℤ ↦ (F n : Type s)) h) ((F i).isModule.smul r z) =
      (F j).isModule.smul r
        (cast (congrArg (fun n : ℤ ↦ (F n : Type s)) h) z) := by
  subst j
  rfl

private theorem coefficient_up_smul (r : ℤ) (z : AddCircle (1 : ℚ)) :
    (ULift.up (r • z) : coefficient.{s}) =
      coefficient.{s}.isModule.smul r (ULift.up z) := by
  exact intLinear_of_add (AddCommGroup.toIntModule (AddCircle (1 : ℚ)))
    coefficient.{s}.isModule ULift.up (fun _ _ ↦ rfl) r z

private theorem coefficient_down_smul (r : ℤ) (z : coefficient.{s}) :
    (coefficient.{s}.isModule.smul r z).down = r • z.down := by
  cases z with
  | up z => exact congrArg ULift.down (coefficient_up_smul.{s} r z).symm

private theorem character_smul_apply (P : ModuleCat.{s} ℤ)
    (c : CharacterModule P) (r : ℤ) (z : P) :
    ((CharacterModule.instModule ℤ P).smul r c) z = r • c z := by
  change c (P.isModule.smul r z) = _
  exact intLinear_of_add P.isModule (AddCommGroup.toIntModule (AddCircle (1 : ℚ)))
    c (fun x y ↦ c.map_add x y) r z

end DifferentialGradedModule.TensorCharacter
