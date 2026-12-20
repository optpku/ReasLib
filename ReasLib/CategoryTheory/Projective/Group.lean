/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.Algebra.Category.Grp.EpiMono

/-!
# Projective groups

A group `P` is projective in `GrpCat` if and only if every homomorphism from `P` to
the codomain of a surjective group homomorphism lifts through that surjection.
This is the categorical lifting property specialized using the fact that
epimorphisms in `GrpCat` are precisely the surjective homomorphisms.
-/

@[expose] public section

universe u

open CategoryTheory

namespace CategoryTheory.Projective

/-- A group object is projective exactly when every homomorphism out of it lifts
along each surjective group homomorphism. -/
theorem grp_iff_lifts_surjective
    {P : Type u} [Group P] :
    Projective (GrpCat.of P) ↔
      ∀ ⦃G H : Type u⦄ [Group G] [Group H]
        (γ : G →* H) (_ : Function.Surjective γ) (π : P →* H),
        ∃ φ : P →* G, γ.comp φ = π := by
  constructor
  · intro hP G H _ _ γ hγ π
    -- Local instance justification (proof-local temporary data): scoped categorical witness.
    letI : Projective (GrpCat.of P) := hP
    let γ' : GrpCat.of G ⟶ GrpCat.of H := GrpCat.ofHom γ
    let π' : GrpCat.of P ⟶ GrpCat.of H := GrpCat.ofHom π
    -- Local instance justification (proof-local temporary data): surjectivity supplies Epi.
    haveI : Epi γ' := (GrpCat.epi_iff_surjective γ').2 hγ
    refine ⟨(factorThru π' γ').hom, ?_⟩
    ext x
    change γ ((factorThru π' γ').hom x) = π x
    exact DFunLike.congr_fun (congrArg GrpCat.Hom.hom (factorThru_comp π' γ')) x
  · intro hLift
    refine ⟨fun {G H} π γ ↦ ?_⟩
    intro _hγepi
    have hγ : Function.Surjective γ.hom := (GrpCat.epi_iff_surjective γ).1 inferInstance
    obtain ⟨φ, hφ⟩ := hLift γ.hom hγ π.hom
    refine ⟨GrpCat.ofHom φ, ?_⟩
    ext x
    simpa using DFunLike.congr_fun hφ x

end CategoryTheory.Projective
