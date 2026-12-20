/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.Algebra.Field.Subfield.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Decent

/-! # Actual residual-field data for a quasi-separated algebraic space

Starting with a quotient representative Spec K → X, take the equalizer
subfield of the two actual maps K → Γ(Spec K ×_X Spec K, O).
Descent only inverts specified restriction maps. The residual-point
theorem's geometric laws are kept separate from all concrete data.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.ResidualPoint

variable {S : Scheme.{u}} (X : AlgebraicSpace S) [AlgebraicSpace.IsQuasiSeparated X]
    (x : Points X)

/-- Quotient.out uses the actual representative equivalence class, not an
admitted existence theorem about monomorphic residue-field points. -/
def representative : FieldValuedPoint X := Quotient.out x

/-- The original X diagonal supplies this actual self-relation scheme. -/
def relation : Over S :=
  (Functor.relativelyRepresentable.of_diag X.representableDiagonal
    (representative X x).hom).pullback (representative X x).hom

def leftProjection : relation X x ⟶ (representative X x).overObj :=
  (Functor.relativelyRepresentable.of_diag X.representableDiagonal
    (representative X x).hom).fst' (representative X x).hom

def rightProjection : relation X x ⟶ (representative X x).overObj :=
  (Functor.relativelyRepresentable.of_diag X.representableDiagonal
    (representative X x).hom).snd (representative X x).hom

/-- The two actual ring maps from the field into the relation's functions. -/
def leftRing : (representative X x).K →+* Γ((relation X x).left, ⊤) :=
  ((Scheme.ΓSpecIso (.of (representative X x).K)).inv ≫ (leftProjection X x).left.appTop).hom

def rightRing : (representative X x).K →+* Γ((relation X x).left, ⊤) :=
  ((Scheme.ΓSpecIso (.of (representative X x).K)).inv ≫ (rightProjection X x).left.appTop).hom

omit [AlgebraicSpace.IsQuasiSeparated X] in
/-- Two unital maps out of a field agreeing on a scalar also agree on its
inverse: zero is immediate; otherwise both images of the inverse are the
unique inverse of their common unit image. No element is selected here. -/
theorem inverse_coherence (a : (representative X x).K)
    (ha : leftRing X x a = rightRing X x a) :
    leftRing X x a⁻¹ = rightRing X x a⁻¹ := by
  by_cases hzero : a = 0
  · subst a
    simp
  · have hl : leftRing X x a * leftRing X x a⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hzero, map_one]
    have hr : rightRing X x a * rightRing X x a⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hzero, map_one]
    calc
      leftRing X x a⁻¹ = leftRing X x a⁻¹ * (rightRing X x a * rightRing X x a⁻¹) := by
        rw [hr, mul_one]
      _ = (leftRing X x a⁻¹ * leftRing X x a) * rightRing X x a⁻¹ := by
        rw [← ha, mul_assoc]
      _ = rightRing X x a⁻¹ := by rw [mul_comm (leftRing X x a⁻¹), hl, one_mul]

/-- The source field is the concrete equalizer subfield inside K. -/
def invariantField : Subfield (representative X x).K where
  carrier := {a | leftRing X x a = rightRing X x a}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by intro a b ha hb; simpa using congrArg₂ (· + ·) ha hb
  mul_mem' := by intro a b ha hb; simpa using congrArg₂ (· * ·) ha hb
  neg_mem' := by intro a ha; simpa using congrArg Neg.neg ha
  inv_mem' := inverse_coherence X x

abbrev K := invariantField X x

/-- The actual faithfully flat map of field spectra associated to K₀ ⊆ K. -/
def cover : Spec (.of (representative X x).K) ⟶ Spec (.of (K X x)) :=
  Spec.map (CommRingCat.ofHom (invariantField X x).subtype)

theorem cover_faithfullyFlat : (invariantField X x).subtype.FaithfullyFlat := by
  -- Local instance justification (defeq pin): Use the displayed invariant-subfield inclusion as the scalar action when proving this field extension faithfully flat.
  letI : Algebra (K X x) (representative X x).K := (invariantField X x).subtype.toAlgebra
  change Module.FaithfullyFlat (K X x) (representative X x).K
  infer_instance

/-- The actual Čech pair of the displayed field cover. -/
abbrev cech := pullback (cover X x) (cover X x)

/-- Restriction of actual scheme morphisms to the actual faithfully flat cover. -/
def baseRestriction : (Spec (.of (K X x)) ⟶ S) →
    {h : Spec (.of (representative X x).K) ⟶ S //
      pullback.fst (cover X x) (cover X x) ≫ h =
        pullback.snd (cover X x) (cover X x) ≫ h} := fun h ↦
  ⟨cover X x ≫ h, by
    simpa only [Category.assoc] using
      congrArg (fun a ↦ a ≫ h) (pullback.condition (f := cover X x) (g := cover X x))⟩

end AlgebraicGeometry.AlgebraicSpace.ResidualPoint
