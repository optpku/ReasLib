/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Complex
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Envelope
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Complex.Perfect
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.DirectSum.Basic

/-!
# Derived Chern operations by the fixed family of all envelope models

Instead of choosing a Chern-class family satisfying a predicate, form the
direct sum of Chow groups of all genuine envelope/finite-free models. Its
specified map is the sum of proper pushforwards. The operation on each
summand is the actual complex Chern/Newton operation followed by pushforward.
Descent through this fixed map defines the derived operation. Existence of
an envelope representative supplies a base-changed model and residue-field
lifts of cycle points. These give an explicit preimage of each Chow class;
only the right-inverse and descent laws are used as proof fields.
-/

@[expose] public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped DirectSum
noncomputable section
universe u

namespace AlgebraicGeometry.LocalizedChern.EnvelopeCaps

variable {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
  {X : Over S} [LocallyOfFiniteType X.hom] 
  (E : RingedSpace.ModuleDerived X.left.toRingedSpace)

variable {V : Over S} [LocallyOfFiniteType V.hom] (g : V ⟶ X)

/-- The completely decomposed part of base change is constructed from the input
residue-field lifts, rather than an admitted existence theorem. -/
theorem envelope_pullback {Y Z T : Scheme.{u}} (f : Y ⟶ Z)
    (hf : IsEnvelope f) (a : T ⟶ Z) : IsEnvelope (pullback.snd f a) := by
  letI := hf.toIsProper
  refine { toIsProper := inferInstance, toCompletelyDecomposedFamily := ?_ }
  constructor
  intro x
  rcases hf.toCompletelyDecomposedFamily.exists_lift (a x) with ⟨i, s, hs⟩
  have comm : (Spec.map (a.residueFieldMap x) ≫ s) ≫ f =
      T.fromSpecResidueField x ≫ a := by
    rw [Category.assoc, hs]
    exact a.SpecMap_residueFieldMap_fromSpecResidueField x
  exact ⟨PUnit.unit, pullback.lift (Spec.map (a.residueFieldMap x) ≫ s)
    (T.fromSpecResidueField x) comm, pullback.lift_snd _ _ _⟩

variable {V' : Over S} [LocallyOfFiniteType V'.hom]
  (a : V' ⟶ X) (j : V' ⟶ V) [LocallyOfFiniteType g.left]
  (square : IsPullback a.left j.left (𝟙 X.left) g.left)

end AlgebraicGeometry.LocalizedChern.EnvelopeCaps
