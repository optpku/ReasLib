/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.DimensionFunction.FlatCompatibility
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import ReasLib.RingTheory.Catenary.Universally
public import ReasLib.Topology.Specialization.Dimension

/-!
# Spectra of finite intermediate fields

This module defines the inverse system of spectra of the finite-dimensional intermediate
fields in a field extension, together with its canonical cone and the geometric properties
used by flat base change.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.FieldExtension

variable (k K : Type u) [Field k] [Field K] [Algebra k K]

/-- A finite intermediate field of the extension `K / k`. -/
abbrev FiniteIntermediateField :=
  {L : IntermediateField k K // FiniteDimensional k L}

namespace FiniteIntermediateField

/-- Regard a finite-dimensional intermediate field as a finite intermediate field. -/
def of (L : IntermediateField k K) [FiniteDimensional k L] :
    FiniteIntermediateField k K :=
  ⟨L, inferInstance⟩

/-- The underlying intermediate field of a finite intermediate field. -/
def toIntermediateField (L : FiniteIntermediateField k K) : IntermediateField k K :=
  L.1

end FiniteIntermediateField

/-- The affine scheme associated to a finite intermediate field. -/
abbrev finiteIntermediateSpec (L : FiniteIntermediateField k K) : Scheme.{u} :=
  Spec (CommRingCat.of (L.toIntermediateField k K))

/-- The spectrum map associated to an inclusion of finite intermediate fields. -/
noncomputable def finiteIntermediateSpecMap {L M : FiniteIntermediateField k K}
    (h : L ≤ M) : finiteIntermediateSpec k K M ⟶ finiteIntermediateSpec k K L :=
  Comparison.baseMap (IntermediateField.inclusion h)

/-- The structure map from a finite intermediate spectrum to `Spec k`. -/
noncomputable def finiteIntermediateStructureMap (L : FiniteIntermediateField k K) :
    finiteIntermediateSpec k K L ⟶ Spec (CommRingCat.of k) :=
  FieldExtension.specMap k L.1

/-- The canonical map from `Spec K` to a finite intermediate spectrum. -/
noncomputable def finiteIntermediateConeMap (L : FiniteIntermediateField k K) :
    Spec (CommRingCat.of K) ⟶ finiteIntermediateSpec k K L :=
  Spec.map (CommRingCat.ofHom (L.toIntermediateField k K).val)

/-- The finite intermediate fields form a nonempty indexing type. -/
theorem finiteIntermediateField_nonempty : Nonempty (FiniteIntermediateField k K) :=
  ⟨⟨⊥, FiniteDimensional.of_finrank_pos (by simp [IntermediateField.finrank_bot])⟩⟩

/-- The spectrum map of a field extension is flat. -/
theorem specMap_flat : Flat (FieldExtension.specMap k K) :=
  inferInstance

/-- Every finite-intermediate-field structure map is affine. -/
theorem finiteIntermediateStructureMap_affine :
    ∀ L : FiniteIntermediateField k K,
      IsAffineHom (finiteIntermediateStructureMap k K L) :=
  fun _ => inferInstance

/-- Every finite-intermediate-field structure map is flat. -/
theorem finiteIntermediateStructureMap_flat :
    ∀ L : FiniteIntermediateField k K,
      Flat (finiteIntermediateStructureMap k K L) :=
  fun _ => inferInstance

/-- Every transition map in the finite-intermediate-spectrum diagram is flat. -/
theorem finiteIntermediateTransitionMaps_flat :
    ∀ (L M : FiniteIntermediateField k K) (h : L ≤ M),
      Flat (finiteIntermediateSpecMap k K h) :=
  fun _ _ _ => inferInstance

/-- Every leg of the finite-intermediate-spectrum cone is flat. -/
theorem finiteIntermediateConeMaps_flat :
    ∀ L : FiniteIntermediateField k K,
      Flat (finiteIntermediateConeMap k K L) :=
  fun _ => inferInstance

/-- The constant-zero grading is a dimension function on every finite intermediate spectrum. -/
theorem finiteIntermediateStageDimensions :
    ∀ L : FiniteIntermediateField k K,
      IsDimensionFunction (fun _ : finiteIntermediateSpec k K L ↦ (0 : ℤ)) :=
  fun _ => inferInstance

end AlgebraicGeometry.FieldExtension
