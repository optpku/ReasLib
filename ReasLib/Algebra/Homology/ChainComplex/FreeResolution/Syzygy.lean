/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.ChainComplex.FreeResolution

/-!
# Syzygies of an augmented chain complex

@stack 00NG

This file owns the canonical syzygy tower attached to an augmentation of a chain complex to a
module concentrated in degree zero.  The tower is bundled as objects of `ModuleCat`, so its
additive and module structures are inherited from the object rather than reconstructed by local
instances at every use site.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace ChainComplex

variable {R : Type u} [Ring R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {F : ChainComplex (ModuleCat.{v} R) ℕ}

/-- The syzygy tower of an augmentation `π : F ⟶ moduleSingle R M`.

The zeroth object is `M`, the first object is the augmentation kernel, and the `(n + 2)`nd object
is the kernel of `F.d (n + 1) n`.  Returning a `ModuleCat` object makes the canonical module
structure available to downstream constructions without local instance pins.
-/
@[stacks 00NG "syzygy tower of an augmented resolution"]
noncomputable def syzygy (π : F ⟶ moduleSingle R M) : ℕ → ModuleCat.{v} R
  | 0 => ModuleCat.of R M
  | 1 => ModuleCat.of R (LinearMap.ker (π.f 0).hom)
  | n + 2 => ModuleCat.of R (LinearMap.ker (F.d (n + 1) n).hom)

namespace Syzygy

/-- The canonical inclusion of the `(n + 1)`st syzygy into the `n`th chain term. -/
@[stacks 00NG "syzygy inclusion into the chain term"]
noncomputable def inclusion (π : F ⟶ moduleSingle R M) :
    ∀ n, syzygy π (n + 1) ⟶ F.X n
  | 0 => ModuleCat.ofHom (LinearMap.ker (π.f 0).hom).subtype
  | 1 => ModuleCat.ofHom (LinearMap.ker (F.d 1 0).hom).subtype
  | n + 2 => ModuleCat.ofHom (LinearMap.ker (F.d (n + 2) (n + 1)).hom).subtype

end Syzygy

end ChainComplex
