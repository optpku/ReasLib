/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.ClosedSubscheme
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Module
public import Mathlib.RingTheory.Ideal.IsPrincipal
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Principal homogeneous ideals of projective closed subschemes

Codimension-one closed subschemes without embedded points over a Noetherian unique
factorization domain have principal homogeneous ideals.
-/

@[expose] public section

open Set TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveSpace.ClosedSubscheme

/-- A closed subscheme of projective `n`-space has components of dimension `n - 1` if this
holds for every irreducible component when `n` is positive; when `n = 0`, it has no irreducible
components. -/
def ComponentsHaveDimension (k : Type u) [Field k] (n : ℕ)
    (Z : (ProjectiveSpace.scheme k n).IdealSheafData) : Prop :=
  if 0 < n then
    ∀ C : irreducibleComponents Z.subscheme,
      topologicalKrullDim (C : Set Z.subscheme) = ((n - 1 : ℕ) : WithBot ℕ∞)
  else
    IsEmpty (irreducibleComponents Z.subscheme)

end AlgebraicGeometry.ProjectiveSpace.ClosedSubscheme
