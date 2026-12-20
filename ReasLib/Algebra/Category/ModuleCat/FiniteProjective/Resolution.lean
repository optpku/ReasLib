/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.ModuleCat.FiniteProjective
public import ReasLib.Algebra.Homology.ChainComplex.FreeResolution
public import ReasLib.Algebra.Category.ModuleCat.ProjectiveResolution.Bounded
public import ReasLib.CategoryTheory.Abelian.Projective.Resolution.Syzygy

/-!
# Bounded finite-projective resolutions of modules

This leaf owns `CategoryTheory.ModuleCat.FiniteProjective.HasResolutionLE`, the finite-term,
finite-projective resolution predicate for `ModuleCat`.  `ModuleCat.HasFinProjResLE` is retained as
a transparent compatibility view for existing chapter consumers.  The categorical
bounded-resolution owner lives in `CategoryTheory.ProjectiveResolution.HasLengthLE`; this
module-level predicate is the finite-projective view used by module and commutative-algebra
applications.

The positive-length branch deliberately stores the terms in the full subcategory
`ModuleCat.FiniteProjective`.  Thus finiteness and projectivity are carried by the term owner and
are not repeated as ambient instance arguments at every consumer.
-/

@[expose] public section

universe u v

open CategoryTheory

namespace CategoryTheory.ModuleCat

variable {R : Type u} [Ring R]

namespace FiniteProjective

/-- A finite-projective resolution of `M` of length at most `d`.

For `d = 0`, this is finite projectivity of `M`.  For `d = n + 1`, it is the exact finite
sequence `P_{n+1} ⟶ ⋯ ⟶ P₀ ⟶ M`, with surjective augmentation and injective top differential,
where every `Pᵢ` is an object of `ModuleCat.FiniteProjective`. The zero branch is the canonical
predicate `Module.FiniteProjective R M`.
-/
@[stacks 0CXE "finite-projective resolution of bounded length"]
def HasResolutionLE
    (M : ModuleCat.{v} R) (d : ℕ) : Prop :=
  match d with
  | 0 => Module.FiniteProjective R M
  | n + 1 =>
      ∃ (P : Fin (n + 2) → ModuleCat.FiniteProjective.{u, v} R)
        (δ : (i : Fin (n + 1)) → P i.succ ⟶ P i.castSucc)
        (π : (P 0).obj ⟶ M),
        Function.Surjective π.hom ∧
          Function.Exact (δ 0).hom π.hom ∧
          (∀ i : Fin n, Function.Exact (δ i.succ).hom (δ i.castSucc).hom) ∧
          Function.Injective (δ (Fin.last n)).hom

end FiniteProjective

/-- Compatibility name for `FiniteProjective.HasResolutionLE`. New code should use the
namespace-first owner. -/
@[stacks 0CXE "finite-projective resolution compatibility view"]
abbrev HasFinProjResLE
    (M : ModuleCat.{v} R) (d : ℕ) : Prop :=
  FiniteProjective.HasResolutionLE M d

end CategoryTheory.ModuleCat
