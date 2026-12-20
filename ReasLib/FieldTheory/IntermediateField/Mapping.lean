/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/FieldTheory/IntermediateField/Basic.lean
  StacksCore/FieldTheory/IntermediateField/Adjoin/Defs.lean
-/

module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.IntermediateField.Basic

/-! # Images, composition and restriction of intermediate fields -/

@[expose] public section

/-- The range of the algebra map from an intermediate field `L` of `E/F` into `E`,
viewed as a subring of `E`, is `L.toSubring`. -/
@[simp]
theorem IntermediateField.range_algebraMap
    {F E : Type*} [Field F] [Field E] [Algebra F E] (L : IntermediateField F E) :
    (algebraMap L E).range = L.toSubring := by ext; simp

@[simp] theorem IntermediateField.map_inj
    {F E K : Type*} [Field F] [Field E] [Field K] [Algebra F E] [Algebra F K]
    (f : E →ₐ[F] K) (E₁ E₂ : IntermediateField F E) :
    E₁.map f = E₂.map f ↔ E₁ = E₂ := (map_injective f).eq_iff

/-- The image of the top intermediate field under a surjective `k`-algebra homomorphism
of fields is the top intermediate field. -/
theorem IntermediateField.map_top_of_surjective
    {k K L : Type*} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] {f : K →ₐ[k] L} (hf : Function.Surjective f) :
    IntermediateField.map f ⊤ = ⊤ := by
  rwa [← AlgHom.fieldRange_eq_map, AlgHom.fieldRange_eq_top]

@[simp] theorem IntermediateField.map_AlgEquiv_top
    {F E K : Type*} [Field F] [Field E] [Field K] [Algebra F E] [Algebra F K] (e : E ≃ₐ[F] K) :
    (⊤ : IntermediateField F E).map (AlgHom.ofClass e) = ⊤ :=
  IntermediateField.map_top_of_surjective e.surjective

theorem IntermediateField.fieldRange_comp
    {F E K L : Type*} [Field F] [Field E] [Field K] [Field L]
    [Algebra F E] [Algebra F K] [Algebra F L]
    (e : E →ₐ[F] K) (φ : K →ₐ[F] L) :
    (φ.comp e).fieldRange = e.fieldRange.map φ := by
  simp [AlgHom.fieldRange_eq_map, map_map]

theorem IntermediateField.restrictScalars_adjoin'
    {K M N : Type*} [Field K] [Field M] [Field N]
    [Algebra K M] [Algebra K N] [Algebra M N] [IsScalarTower K M N]
    (s : Set N) : (adjoin M s).restrictScalars K = adjoin K (Set.range (algebraMap M N) ∪ s) := by
  let M' : IntermediateField K N := (Algebra.algHom K M N).fieldRange
  let e : M ≃ₐ[K] M' := (botEquiv M N).symm.restrictScalars K
  rw [restrictScalars_adjoin_of_algEquiv e rfl, restrictScalars_adjoin]
  rfl
