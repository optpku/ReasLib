/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.QuotientSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Extension.Standard.Sheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Syntomic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Smooth.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat.Cover
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation
public import ReasLib.CategoryTheory.Sites.Family.Covering

/-!
# Local surjectivity for quotient sheaves of scheme pre-relations

For the standard topologies on schemes, equality in a quotient sheaf is characterized by
relation witnesses on a covering family. Consequently, the represented relation maps locally
surjectively onto the kernel pair of the quotient map.
-/

@[expose] public section

open CategoryTheory Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.PreRelation

/-- Equality in the universe-raised quotient is exactly the original point relation when the
pre-relation is a pre-equivalence relation. -/
private lemma uliftQuot_eq_iff_pointRel {S : Scheme.{u}} {U T : Over S}
    (P : PreRelation U) (hP : P.IsPreEquivalence) (x y : T ⟶ U) :
    ULift.up (Quot.mk (P.pointRel T) x) = ULift.up (Quot.mk (P.pointRel T) y) ↔
      P.pointRel T x y := by
  constructor
  · intro hxy
    have hmk : P.quotientMk.app (op T) x = P.quotientMk.app (op T) y := by
      change Quot.mk (P.pointRel T) x = Quot.mk (P.pointRel T) y
      exact congrArg ULift.down hxy
    exact (P.quotientMk_eq_iff_of_isPreEquivalence hP T x y).1 hmk
  · intro hxy
    have hmk : P.quotientMk.app (op T) x = P.quotientMk.app (op T) y :=
      (P.quotientMk_eq_iff_of_isPreEquivalence hP T x y).2 hxy
    change Quot.mk (P.pointRel T) x = Quot.mk (P.pointRel T) y at hmk
    exact congrArg ULift.up hmk

/-- Equality of quotient classes is equivalent to local point-relation data on a covering
family. -/
lemma quotientClass_eq_iff_exists_cover_pointRel {S : Scheme.{u}} (τ : StandardTopology)
    {U : Over S} (P : PreRelation U) (hP : P.IsPreEquivalence)
    (T : Over S) (a b : T ⟶ U) :
    P.quotientClass (τ.overTopology S) a = P.quotientClass (τ.overTopology S) b ↔
      ∃ 𝒳 : SemiRepresentableFamily.Over.{u + 1} T,
        SemiRepresentableFamily.Over.IsCovering (τ.overTopology S).toPrecoverage 𝒳 ∧
          ∀ i : 𝒳.index,
            P.pointRel ((𝒳.obj i).left) ((𝒳.obj i).hom ≫ a) ((𝒳.obj i).hom ≫ b) := by
  constructor
  · intro h
    let F := P.quotientPresheaf ⋙ CategoryTheory.uliftFunctor.{u + 1, u}
    let x : F.obj (op T) := ULift.up (Quot.mk (P.pointRel T) a)
    let y : F.obj (op T) := ULift.up (Quot.mk (P.pointRel T) b)
    have hxy :
        (CategoryTheory.toSheafify (τ.overTopology S) F).app (op T) x =
          (CategoryTheory.toSheafify (τ.overTopology S) F).app (op T) y := by
      change P.quotientClass (τ.overTopology S) a = P.quotientClass (τ.overTopology S) b
      simpa [F, x, y, quotientClass_def] using h
    let α : F ⟶ CategoryTheory.sheafify (τ.overTopology S) F :=
      CategoryTheory.toSheafify (τ.overTopology S) F
    let hloc : CategoryTheory.Presheaf.IsLocallyInjective (τ.overTopology S) α := inferInstance
    change α.app (op T) x = α.app (op T) y at hxy
    let R : CategoryTheory.Sieve T := CategoryTheory.Presheaf.equalizerSieve (F := F) x y
    have hR : R ∈ τ.overTopology S T := hloc.equalizerSieve_mem x y hxy
    let 𝒢 : CategoryTheory.Presieve.GeneratingFamily R.arrows :=
      CategoryTheory.Presieve.GeneratingFamily.ofUncurry R.arrows
    refine ⟨𝒢.family, ?_, ?_⟩
    · rw [CategoryTheory.SemiRepresentableFamily.Over.isCovering_toPrecoverage_iff]
      simpa [CategoryTheory.SemiRepresentableFamily.Over.toSieve, 𝒢.generates,
        CategoryTheory.Sieve.generate_sieve] using hR
    · intro i
      have hi :
          F.map (𝒢.family.obj i).hom.op x = F.map (𝒢.family.obj i).hom.op y := by
        change R ((𝒢.family.obj i).hom)
        exact i.2
      have hquot :
          Quot.mk (P.pointRel ((𝒢.family.obj i).left)) ((𝒢.family.obj i).hom ≫ a) =
            Quot.mk (P.pointRel ((𝒢.family.obj i).left)) ((𝒢.family.obj i).hom ≫ b) := by
        change P.quotientPresheaf.map (𝒢.family.obj i).hom.op (Quot.mk (P.pointRel T) a) =
          P.quotientPresheaf.map (𝒢.family.obj i).hom.op (Quot.mk (P.pointRel T) b)
        rw [P.quotientPresheaf_map_mk, P.quotientPresheaf_map_mk]
        exact congrArg ULift.down hi
      exact (uliftQuot_eq_iff_pointRel P hP _ _).1
        (congrArg (ULift.up.{u + 1, u}) hquot)
  · rintro ⟨𝒳, h𝒳, hpoint⟩
    let xa : PUnit.{u + 2} ⟶ (P.quotientSheaf (τ.overTopology S)).1.obj (op T) :=
      TypeCat.ofHom (fun _ ↦ P.quotientClass (τ.overTopology S) a)
    let xb : PUnit.{u + 2} ⟶ (P.quotientSheaf (τ.overTopology S)).1.obj (op T) :=
      TypeCat.ofHom (fun _ ↦ P.quotientClass (τ.overTopology S) b)
    have hcover :
        CategoryTheory.Sieve.ofArrows (fun i : 𝒳.index ↦ (𝒳.obj i).left)
          (fun i ↦ (𝒳.obj i).hom) ∈ τ.overTopology S T := by
      simpa [CategoryTheory.SemiRepresentableFamily.Over.toSieve] using
        (CategoryTheory.SemiRepresentableFamily.Over.isCovering_toPrecoverage_iff
          (τ.overTopology S) 𝒳).1 h𝒳
    have hEq : xa = xb := by
      apply CategoryTheory.Presheaf.IsSheaf.hom_ext_ofArrows
        (hP := (P.quotientSheaf (τ.overTopology S)).2)
        (f := fun i : 𝒳.index ↦ (𝒳.obj i).hom)
        (hf := hcover)
      intro i
      apply ConcreteCategory.hom_ext
      intro z
      cases z
      simp only [xa, xb, comp_apply]
      calc
        (P.quotientSheaf (τ.overTopology S)).1.map (𝒳.obj i).hom.op
            (P.quotientClass (τ.overTopology S) a) =
          P.quotientClass (τ.overTopology S) ((𝒳.obj i).hom ≫ a) :=
            quotientClass_map (τ.overTopology S) P (𝒳.obj i).hom a
        _ = P.quotientClass (τ.overTopology S) ((𝒳.obj i).hom ≫ b) := by
          rw [quotientClass_def, quotientClass_def]
          exact congrArg
            ((CategoryTheory.toSheafify (τ.overTopology S)
              (P.quotientPresheaf ⋙ CategoryTheory.uliftFunctor.{u + 1, u})).app
                (op ((𝒳.obj i).left)))
            ((uliftQuot_eq_iff_pointRel P hP _ _).2 (hpoint i))
        _ = (P.quotientSheaf (τ.overTopology S)).1.map (𝒳.obj i).hom.op
              (P.quotientClass (τ.overTopology S) b) := by
          symm
          exact quotientClass_map (τ.overTopology S) P (𝒳.obj i).hom b
    exact ConcreteCategory.congr_hom hEq PUnit.unit

end AlgebraicGeometry.Scheme.PreRelation
