/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.FiniteType

/-!
# Homogeneous derivations of degree zero

For an internally graded commutative algebra over a field `k`, a `k`-derivation
has degree zero if it maps each homogeneous component into itself. These
derivations form a `k`-submodule of the module of all `k`-derivations from the
algebra to itself, since addition and scalar multiplication preserve this condition.
-/

@[expose] public section

universe u

section HomogeneousDerivations

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]

namespace Derivation

/-- A derivation is homogeneous of degree 0 when it preserves every homogeneous piece. -/
def IsHomogeneous (𝒜 : ℕ → Submodule k A) (D : Derivation k A A) : Prop :=
  ∀ d x, x ∈ 𝒜 d → D x ∈ 𝒜 d

end Derivation

namespace GradedAlgebra

/-- Homogeneous degree-0 `k`-derivations of an internally graded algebra, as a `k`-submodule of
all `k`-derivations. -/
def homogeneousDerivations (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] :
    Submodule k (Derivation k A A) where
  carrier := {D | D.IsHomogeneous 𝒜}
  add_mem' := fun hleft hright degree value hvalue ↦
    (𝒜 degree).add_mem (hleft degree value hvalue) (hright degree value hvalue)
  zero_mem' := fun degree _ _ ↦ (𝒜 degree).zero_mem
  smul_mem' := fun scalar _ hderivation degree value hvalue ↦
    (𝒜 degree).smul_mem scalar (hderivation degree value hvalue)

/-- Membership in `homogeneousDerivations` is degree-0 homogeneity. -/
theorem mem_homogeneousDerivations (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]
    {D : Derivation k A A} :
    D ∈ homogeneousDerivations 𝒜 ↔ D.IsHomogeneous 𝒜 := Iff.rfl

end GradedAlgebra

end HomogeneousDerivations

namespace GradedAlgebra

end GradedAlgebra
