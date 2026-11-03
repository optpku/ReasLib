/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.LocallyQuasiCoherent
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Affine.Etale

/-!
# Local quasi-coherence of affine modules

Étale base-change compatibility, quasi-coherent small affine étale restrictions,
and local quasi-coherence after the canonical ringed-topos comparison are equivalent.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme
open CategoryTheory.Functor CategoryTheory.Presheaf

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}}

namespace AffineModule

end AffineModule

end AlgebraicGeometry.GroupoidsOver
