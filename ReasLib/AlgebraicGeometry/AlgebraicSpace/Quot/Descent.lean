/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Quot.Restriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Cover.Fpqc
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat.Composition
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat.BaseChange
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Fpqc descent of quotient points

Restriction to an fpqc family, together with fpqc refinements of its pairwise overlaps,
presents the quotient functor and its finite-presentation subfunctor as equalizers.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits Opposite

noncomputable section

universe u v w

namespace AlgebraicGeometry.AlgebraicSpace.Quot

variable {S : Scheme.{u}} {X B : AlgebraicSpace S}

/-- The composite `X_ijk ⟶ X` of an overlap member with `pr₀` and `X_i ⟶ X`. -/
def tripleToX {I : Type v} (family : I → Over X) {K : I → I → Type w}
    (overlap : ∀ i j, K i j → Over (pullback (family i).hom (family j).hom))
    (i j : I) (k : K i j) : (overlap i j k).left ⟶ X :=
  (overlap i j k).hom ≫ pullback.fst (family i).hom (family j).hom ≫
    (family i).hom

/-- The first projection composite of an overlap member recovers `tripleToX`. -/
theorem tripleToX_fst_eq {I : Type v} (family : I → Over X) {K : I → I → Type w}
    (overlap : ∀ i j, K i j → Over (pullback (family i).hom (family j).hom))
    (i j : I) (k : K i j) :
    ((overlap i j k).hom ≫ pullback.fst (family i).hom (family j).hom) ≫
        (family i).hom =
      tripleToX family overlap i j k :=
  Category.assoc (overlap i j k).hom
    (pullback.fst (family i).hom (family j).hom) (family i).hom

/-- The second projection composite of an overlap member recovers `tripleToX`. -/
theorem tripleToX_snd_eq {I : Type v} (family : I → Over X) {K : I → I → Type w}
    (overlap : ∀ i j, K i j → Over (pullback (family i).hom (family j).hom))
    (i j : I) (k : K i j) :
    ((overlap i j k).hom ≫ pullback.snd (family i).hom (family j).hom) ≫
        (family j).hom =
      tripleToX family overlap i j k :=
  (Category.assoc (overlap i j k).hom
      (pullback.snd (family i).hom (family j).hom) (family j).hom).trans
    (congrArg ((overlap i j k).hom ≫ ·)
      (pullback.condition :
          pullback.fst (family i).hom (family j).hom ≫ (family i).hom =
            pullback.snd (family i).hom (family j).hom ≫ (family j).hom).symm)

/-- Associativity identifying restriction along `X_ijk ⟶ X_i` with `tripleToX`. -/
theorem tripleToX_fst_comp_eq (f : X ⟶ B) {I : Type v} (family : I → Over X)
    {K : I → I → Type w}
    (overlap : ∀ i j, K i j → Over (pullback (family i).hom (family j).hom))
    (i j : I) (k : K i j) :
    ((overlap i j k).hom ≫ pullback.fst (family i).hom (family j).hom) ≫
        ((family i).hom ≫ f) =
      tripleToX family overlap i j k ≫ f :=
  ((Category.assoc
        ((overlap i j k).hom ≫ pullback.fst (family i).hom (family j).hom)
        (family i).hom f).symm).trans
    (congrArg (· ≫ f) (tripleToX_fst_eq family overlap i j k))

/-- Associativity identifying restriction along `X_ijk ⟶ X_j` with `tripleToX`. -/
theorem tripleToX_snd_comp_eq (f : X ⟶ B) {I : Type v} (family : I → Over X)
    {K : I → I → Type w}
    (overlap : ∀ i j, K i j → Over (pullback (family i).hom (family j).hom))
    (i j : I) (k : K i j) :
    ((overlap i j k).hom ≫ pullback.snd (family i).hom (family j).hom) ≫
        ((family j).hom ≫ f) =
      tripleToX family overlap i j k ≫ f :=
  ((Category.assoc
        ((overlap i j k).hom ≫ pullback.snd (family i).hom (family j).hom)
        (family j).hom f).symm).trans
    (congrArg (· ≫ f) (tripleToX_snd_eq family overlap i j k))

end AlgebraicGeometry.AlgebraicSpace.Quot
