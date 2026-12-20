/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.MultiplicativeGroup.TamePoints
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.FiniteField.FrobeniusDegree

/-! Canonical Frobenius labels as actual nonempty conjugacy orbits, without selecting a path. -/

@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme TopologicalSpace
noncomputable section
open ProfiniteGrp (hatZ hatZNatCast)
universe u v

namespace MultiplicativeGroupTame

/-- A conjugacy class represented by its actual carrier, with no selected representative. -/
structure ConjugacyOrbit (G : Type u) [Group G] where
  /-- The elements in the conjugacy orbit. -/
  carrier : Set G
  /-- Every conjugacy orbit has a representative. -/
  nonempty : carrier.Nonempty
  /-- Relative to any representative, membership is precisely conjugacy. -/
  mem_iff {g h : G} : g ∈ carrier → (h ∈ carrier ↔ IsConj g h)

namespace ConjugacyOrbit
variable {G : Type u} [Group G]

/-- The canonical orbit projection has the explicit conjugacy predicate as carrier. -/
def ofElement (g : G) : ConjugacyOrbit G where
  carrier := {h | IsConj g h}
  nonempty := ⟨g, IsConj.refl g⟩
  mem_iff := fun hgh ↦ ⟨fun hgi ↦ hgh.symm.trans hgi, fun hhi ↦ hgh.trans hhi⟩

/-- The orbit of an element consists precisely of the elements conjugate to it. -/
theorem mem_ofElement (g h : G) : h ∈ (ofElement g).carrier ↔ IsConj g h := Iff.rfl

end ConjugacyOrbit

variable (k : Type u) [Field k] [Finite k] (η : GeometricPoint (space k))

end MultiplicativeGroupTame
