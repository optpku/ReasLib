/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Preadditive structure on spectral sequences

Morphisms of spectral sequences form additive groups by adding their page maps componentwise.
This owner is independent of any particular page restriction, so page-level functors can reuse
the same preadditive structure without rebuilding operations locally.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v w

namespace CategoryTheory
namespace SpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

section Morphisms

variable {E E' : SpectralSequence C c r₀}

namespace Hom

/-! The explicit proof argument in `pageMap` is intentional: the underlying mathlib field has a
default lower-bound proof, but a family of page maps must quantify over that proof explicitly. -/

/-- The pagewise map of a spectral-sequence morphism, with its lower-bound proof explicit. -/
abbrev pageMap (f : E ⟶ E') :
    ∀ r : {r : ℤ // r₀ ≤ r}, E.page r.1 r.2 ⟶ E'.page r.1 r.2 :=
  fun r ↦ f.hom r.1 r.2

end Hom

end Morphisms

end SpectralSequence
end CategoryTheory
