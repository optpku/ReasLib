/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import ReasLib.CategoryTheory.Sites.Family.Covering

/-!
# Fpqc covering families of schemes

This module relates indexed families in a slice category and fixed-target
scheme covers to the canonical fpqc precoverage. It also gives the finite
affine-refinement characterization of fpqc covering families.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.SemiRepresentableFamily.Over

universe u v

namespace AlgebraicGeometry.Scheme

variable {T : Scheme.{u}} {ι : Type v}

/-- An indexed family over `T` is fpqc-covering when its arrows form a cover
for the canonical fpqc precoverage. -/
@[stacks 022B]
abbrev FpqcCovering (family : ι → Over T) : Prop :=
  IsCovering Scheme.fpqcPrecoverage
    (ofArrows (fun i ↦ (family i).left) fun i ↦ (family i).hom)

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry

variable {T : Scheme.{u}} {ι : Type v}

/-- The finite affine-refinement condition for an indexed family of morphisms
to `T`: every affine open of `T` is the union of images of finitely many
affine opens drawn from the family. -/
def HasAffineRefinement (family : ι → Over T) : Prop :=
  ∀ U : T.Opens, IsAffineOpen U →
    ∃ n : ℕ,
      ∃ a : Fin n → ι,
        ∃ V : (j : Fin n) → ((family (a j)).left).Opens,
          (∀ j : Fin n, IsAffineOpen (V j)) ∧
            (⋃ j : Fin n, (family (a j)).hom.base '' (V j : Set (family (a j)).left.carrier)) =
              (U : Set T.carrier)

/-- An indexed family over `T` is an fpqc covering when its members are flat
and it admits a finite affine refinement over every affine open of `T`. -/
def IsFpqcCovering (family : ι → Over T) : Prop :=
  (∀ i : ι, Flat (family i).hom) ∧ HasAffineRefinement family

/-- A fixed-target fpqc cover in the canonical fpqc precoverage. -/
abbrev FpqcCover (T : Scheme.{u}) :=
  T.Cover Scheme.fpqcPrecoverage

namespace FpqcCover

end FpqcCover

end AlgebraicGeometry
