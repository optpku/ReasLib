/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.HomologicalComplex
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Derivation
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Bilinear
public import ReasLib.Algebra.Category.ModuleCat.ExteriorPower.Multiplication
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.ExteriorPower
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationBaseChange
public import ReasLib.CategoryTheory.Sites.Derived.GlobalSectionsRestriction
public import ReasLib.AlgebraicGeometry.Crystalline.Connection
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Category.Grp.Ulift
public import ReasLib.Algebra.Homology.Embedding.Functor

/-! # Derived restriction of crystalline de Rham complexes -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Crystalline
open CrystallineModuleSheaf CrystallineModuleSheaf.CrisModuleSheaf
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry
open TopologicalSpace

universe u uC vC

namespace AlgebraicGeometry.Scheme.Crystalline

private instance liftPreservesZero {C : Type uC} [Category.{vC} C]
    (J : GrothendieckTopology C) :
    (sheafCompose J AddCommGrpCat.uliftFunctor.{u + 1, u}).PreservesZeroMorphisms where
  map_zero := by intros; ext U x; rfl

set_option backward.privateInPublic true in
private def liftComplex {C : Type uC} [Category.{vC} C]
    (J : GrothendieckTopology C)
    (K : CochainComplex (Sheaf J AddCommGrpCat.{u}) ℕ) :
    CochainComplex (Sheaf J AddCommGrpCat.{u + 1}) ℕ where
  X i := (sheafCompose J AddCommGrpCat.uliftFunctor.{u + 1, u}).obj (K.X i)
  d i j := (sheafCompose J AddCommGrpCat.uliftFunctor.{u + 1, u}).map (K.d i j)
  shape i j h := by
    rw [K.shape i j h]
    ext U x
    rfl
  d_comp_d' i j k _ _ := by
    rw [← Functor.map_comp, K.d_comp_d]
    ext U x
    rfl

private theorem dividedPowersEquivMorphism {R R' : Type*} [CommRing R] [CommRing R']
    {J : Ideal R} {J' : Ideal R'} {e : R ≃+* R'} (h : J.map e = J')
    (δ : DividedPowers J) : δ.IsDPMorphism (DividedPowers.ofRingEquiv h δ) e.toRingHom := by
  refine ⟨le_of_eq h, ?_⟩
  intro n a ha
  exact DividedPowers.ofRingEquiv_dpow_apply h δ

private theorem quasiCompactOfClosed {A B : Scheme.{u}} (f : A ⟶ B)
    [IsClosedImmersion f] : QuasiCompact f := inferInstance

variable {S : Scheme.{u}} {I : S.IdealSheafData}
variable {γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V)}
variable {h_compatible : ∀ (V : S.affineOpens) (f : Γ(S, V)),
  (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
    (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom}
variable {X : Scheme.{u}} {x₀ : X ⟶ I.subscheme}
variable (p : ℕ) [Fact (Nat.Prime p)]
variable (s : S ⟶ Spec (.of (ULift.{u} (Int.LocalizationAtPrime p))))
variable (h_p : ∀ U : X.affineOpens, IsNilpotent (p : Γ(X, U)))

-- The coefficient-lifting implementation remains private; its public values are
-- the canonical sheaf complexes and their localizations.

end AlgebraicGeometry.Scheme.Crystalline
