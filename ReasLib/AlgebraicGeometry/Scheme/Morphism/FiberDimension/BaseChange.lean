/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.BaseChange
public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.IrreducibleComponent
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.UniversalHomeomorphism
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Factorization
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.Spectral.ConstructibleTopology
import ReasLib.AlgebraicGeometry.Scheme.Topology.Valuation
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberDimension
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Pullback.Point
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# Local fibre dimensions under base change

This leaf records local-ring dimension and residue-field transcendence-degree
formulas for a pullback square of schemes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.FiberDimension

private theorem ringKrullDim_fiberStalkAt_eq_natCast
    {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] (x : X) :
    ringKrullDim (fiberStalkAt f x) =
      ((((ringKrullDim (fiberStalkAt f x)).unbotD 0).toNat : ℕ) : WithBot ℕ∞) := by
  letI : LocallyOfFiniteType (f.fiberToSpecResidueField (f x)) :=
    Scheme.Hom.instLocallyOfFiniteType_fiberToSpecResidueField f (f x)
  letI : IsLocallyNoetherian (f.fiber (f x)) :=
    LocallyOfFiniteType.isLocallyNoetherian (f.fiberToSpecResidueField (f x))
  letI : FiniteRingKrullDim (fiberStalkAt f x) := inferInstance
  obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp
    (ringKrullDim_ne_bot (R := fiberStalkAt f x))
  have hdt : d ≠ ⊤ := by
    intro hdt
    apply ringKrullDim_ne_top (R := fiberStalkAt f x)
    rw [← hd, hdt]
    rfl
  lift d to ℕ using hdt
  simp [← hd]

private theorem eq_natCast_sub_of_add_eq
    (a : WithBot ℕ∞) (m n : ℕ) (ha : 0 ≤ a)
    (h : a + (m : WithBot ℕ∞) = n) :
    a = ((n - m : ℕ) : WithBot ℕ∞) := by
  have hmn : (m : WithBot ℕ∞) ≤ n := by
    calc
      (m : WithBot ℕ∞) = 0 + m := (zero_add _).symm
      _ ≤ a + m := add_le_add ha le_rfl
      _ = n := h
  have hmn' : m ≤ n := by exact_mod_cast hmn
  apply (ENat.WithBot.add_natCast_cancel (c := m)).mp
  rw [h, ← Nat.cast_add, Nat.sub_add_cancel hmn']

private theorem exists_point_ringKrullDim_stalk_eq_zero (F : Scheme.{u}) (z : F) :
    ∃ η : F, ringKrullDim (F.presheaf.stalk η) = 0 := by
  let Z := irreducibleComponent z
  have hZ := irreducibleComponent_mem_irreducibleComponents z
  have hη : IsGenericPoint (isIrreducible_irreducibleComponent (x := z)).genericPoint Z :=
    IsIrreducible.isGenericPoint_genericPoint _ isClosed_irreducibleComponent
  refine ⟨(isIrreducible_irreducibleComponent (x := z)).genericPoint, ?_⟩
  rw [ringKrullDim_stalk_eq_coheight, ← WithBot.coe_zero, WithBot.coe_inj]
  apply Order.coheight_eq_zero.mpr
  intro t ht
  have hsub : Z ⊆ closure ({t} : Set F) := by
    rw [← hη.def]
    exact (Scheme.le_iff_specializes.mp ht).closure_subset
  have hback : closure ({t} : Set F) ⊆ Z :=
    hZ.2 isIrreducible_singleton.closure hsub
  exact Scheme.le_iff_specializes.mpr (hη.specializes (hback (subset_closure (by simp))))

private theorem ringKrullDim_fiberStalkAt_fiberι
    {A B : Scheme.{u}} (m : A ⟶ B) (b : B) (z : m.fiber b) :
    ringKrullDim (fiberStalkAt m (m.fiberι b z)) =
      ringKrullDim ((m.fiber b).presheaf.stalk z) := by
  generalize ha : m.fiberι b z = a
  have hb : m a = b := by
    rw [← ha]
    exact (m.fiberHomeo b z).property
  subst b
  have hz : m.asFiber a = z := by
    apply (m.fiberι (m a)).isEmbedding.injective
    simpa using ha.symm
  change ringKrullDim ((m.fiber (m a)).presheaf.stalk (m.asFiber a)) = _
  rw [hz]

private theorem exists_point_fiberStalkAt_eq_zero
    {A B : Scheme.{u}} (m : A ⟶ B) (a : A) :
    ∃ a' : A, m a' = m a ∧ ringKrullDim (fiberStalkAt m a') = 0 := by
  obtain ⟨η, hη⟩ := exists_point_ringKrullDim_stalk_eq_zero (m.fiber (m a)) (m.asFiber a)
  refine ⟨m.fiberι (m a) η, (m.fiberHomeo (m a) η).property, ?_⟩
  rw [ringKrullDim_fiberStalkAt_fiberι]
  exact hη

end AlgebraicGeometry.Scheme.Hom.FiberDimension
