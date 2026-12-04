/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Kummer.Pairs
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.StructureSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.CommRing
public import ReasLib.Algebra.Category.Ring.Sheaf.Kummer
public import ReasLib.Algebra.Category.Ring.Sheaf.Units.Map
public import ReasLib.CategoryTheory.Sites.Torsor

/-!
# Topologies for Kummer torsors

`AdmissibleTopology S n τ` records the choices of topology for Kummer torsors
of exponent `n` over a scheme `S`. It includes the fppf and syntomic
topologies, and it includes the étale topology when `n` is a unit in the ring
of global sections of `S`.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry RingedSpace
open CategoryTheory.MonoidalCategory
open scoped MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.Kummer

/-- The admissible topologies are fppf, syntomic, and étale with invertible exponent. -/
@[expose]
def AdmissibleTopology (S : Scheme.{u}) (n : ℕ) (τ : StandardTopology) : Prop :=
  τ = .fppf ∨ τ = .syntomic ∨ τ = .etale ∧ IsUnit (n : Γ(S, ⊤))

end AlgebraicGeometry.Scheme.Modules.Kummer
