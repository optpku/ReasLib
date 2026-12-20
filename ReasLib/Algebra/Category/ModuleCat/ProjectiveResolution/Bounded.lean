/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Abelian.Projective.Resolution.Syzygy

/-!
# Coordinate projective resolutions of bounded length

This leaf owns the coordinate presentation of a bounded projective resolution in `ModuleCat`.
It is deliberately separate from `CategoryTheory.ProjectiveResolution.HasLengthLE`: the latter
quantifies over a bundled projective resolution, while this owner exposes the finite `Fin`
sequence and its linear-map exactness clauses for module-theoretic applications.

The historical Chap10 name `HasFiniteProjectiveResolutionLengthLE` is only a compatibility view;
the coordinate owner itself does not assert finite generation.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace CategoryTheory.ModuleCat.ProjectiveResolution

variable {R : Type u} [Ring R]

namespace Coordinate

/-- A coordinate projective resolution of `M` has length at most `d`.

For `d = 0`, this is projectivity of `M`. For `d = n + 1`, it is a finite exact coordinate
sequence of projective terms `P i` ending in a surjective augmentation to `M`, with exact
consecutive maps and an injective top differential.
-/
@[stacks 0CXC "coordinate projective resolution of bounded length"]
def HasLengthLE (M : ModuleCat.{v} R) (d : ℕ) : Prop :=
  match d with
  | 0 => Projective M
  | n + 1 =>
      ∃ (P : Fin (n + 2) → ModuleCat.{v} R),
        (∀ i, Projective (P i)) ∧
          ∃ (δ : (i : Fin (n + 1)) → P i.succ ⟶ P i.castSucc)
            (π : P 0 ⟶ M),
            Function.Surjective π.hom ∧
              Function.Exact (δ 0).hom π.hom ∧
              (∀ i : Fin n, Function.Exact (δ i.succ).hom (δ i.castSucc).hom) ∧
                Function.Injective (δ (Fin.last n)).hom

end Coordinate

end CategoryTheory.ModuleCat.ProjectiveResolution
