/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.AlgebraicGeometry.Scheme.Algebraic
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.IrreducibleComponents
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Over
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.UniversalHomeomorphism
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Normalization.GenericPoints
public import ReasLib.FieldTheory.Separable.Generated

/-!
# Normalization comparison under field extension

This leaf owns the canonical morphism from the normalization after a field
extension to the field extension of the source normalization.  The pullback
model and its projection formulas remain available for constructions that
need to inspect the comparison before applying its geometric properties.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.FieldExtension.Normalization

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- The generic-point residue-field coproduct of a locally algebraic field-extension base change
is quasi-compact. -/
instance instBaseChangeCoproductQuasiCompact
    (X : Over (Spec (CommRingCat.of k))) [LocallyAlgebraic X] :
    QuasiCompact
      (genericPointSpectrumCoproductTo (FieldExtension.baseChange k K X.hom)) := by
  classical
  let Y := FieldExtension.baseChange k K X.hom
  let F := fun η : genericPoints Y ↦ Spec (Y.residueField η.1)
  letI : IsLocallyNoetherian Y :=
    LocallyOfFiniteType.isLocallyNoetherian (FieldExtension.toBase k K X.hom)
  rw [quasiCompact_iff_forall_isAffineOpen]
  intro U hU
  let I : Set (genericPoints Y) := {η | η.1 ∈ U}
  have hfinite : I.Finite := by
    letI : IsAffine (U : Scheme) := hU
    letI : IsNoetherian (U : Scheme) :=
      { toIsLocallyNoetherian := inferInstance
        toCompactSpace := inferInstance }
    have hfiniteU : Finite (genericPoints (U : Scheme)) :=
      genericPoints.finite finite_irreducibleComponents_of_isNoetherian
    let restrictGeneric : I → genericPoints (U : Scheme) := fun η ↦
      ⟨⟨η.1.1, η.2⟩, by
        let f : ↥(U : Scheme) → Y := Subtype.val
        have hf : Topology.IsOpenEmbedding f := U.2.isOpenEmbedding_subtypeVal
        have hpre := preimage_mem_irreducibleComponents η.1.2 hf
          ⟨η.1.1, subset_closure (Set.mem_singleton _), ⟨⟨η.1.1, η.2⟩, rfl⟩⟩
        change closure ({⟨η.1.1, η.2⟩} : Set (U : Scheme)) ∈
          irreducibleComponents (U : Scheme)
        convert hpre using 1
        rw [hf.isOpenMap.preimage_closure_eq_closure_preimage hf.continuous]
        congr 1
        ext z
        change (z = ⟨η.1.1, η.2⟩ ↔ z.1 = η.1.1)
        exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩⟩
    exact @Finite.of_injective _ _ hfiniteU restrictGeneric fun η ξ h ↦
      Subtype.ext (Subtype.ext (congrArg (fun z ↦ z.1.1) h))
  have hleg (η : genericPoints Y) (x : F η) :
      genericPointSpectrumCoproductTo Y (Limits.Sigma.ι F η x) = η.1 := by
    exact (congrArg (fun f : Spec (Y.residueField η.1) ⟶ Y ↦ f x)
      (genericPointSpectrumCoproductTo_ι Y η)).trans
        (Scheme.fromSpecResidueField_apply η.1 x)
  have hpreimage :
      genericPointSpectrumCoproductTo Y ⁻¹' (U : Set Y) =
        ⋃ η ∈ I, Set.range (Limits.Sigma.ι F η) := by
    apply Set.Subset.antisymm
    · intro z hz
      obtain ⟨⟨η, x⟩, rfl⟩ := (sigmaMk F).surjective z
      have hη : η ∈ I := by
        change η.1 ∈ (U : Set Y)
        change genericPointSpectrumCoproductTo Y (sigmaMk F ⟨η, x⟩) ∈ (U : Set Y) at hz
        rw [sigmaMk_mk F η x, hleg η x] at hz
        exact hz
      exact Set.mem_iUnion_of_mem η (Set.mem_iUnion_of_mem hη
        ⟨x, (sigmaMk_mk F η x).symm⟩)
    · intro z hz
      obtain ⟨η, hz⟩ := Set.mem_iUnion.mp hz
      obtain ⟨hη, x, rfl⟩ := Set.mem_iUnion.mp hz
      change genericPointSpectrumCoproductTo Y (Limits.Sigma.ι F η x) ∈ U
      rw [hleg]
      exact hη
  change IsCompact (genericPointSpectrumCoproductTo Y ⁻¹' (U : Set Y))
  rw [hpreimage]
  exact hfinite.isCompact_biUnion fun η _ ↦ isCompact_range (Limits.Sigma.ι F η).continuous

/-- The generic-point residue-field coproduct of a locally algebraic field-extension base change
is quasi-separated. -/
instance instBaseChangeCoproductQuasiSeparated
    (X : Over (Spec (CommRingCat.of k))) [LocallyAlgebraic X] :
    QuasiSeparated
      (genericPointSpectrumCoproductTo (FieldExtension.baseChange k K X.hom)) := by
  let Y := FieldExtension.baseChange k K X.hom
  have : IsLocallyNoetherian (genericPointSpectrumCoproduct Y) := by
    change IsLocallyNoetherian (∐ fun η : genericPoints Y ↦ Spec (Y.residueField η.1))
    rw [isLocallyNoetherian_iff_openCover (sigmaOpenCover _)]
    intro η
    change IsLocallyNoetherian (Spec (Y.residueField η.1))
    infer_instance
  exact QuasiSeparated.of_quasiSeparatedSpace _

end AlgebraicGeometry.FieldExtension.Normalization
