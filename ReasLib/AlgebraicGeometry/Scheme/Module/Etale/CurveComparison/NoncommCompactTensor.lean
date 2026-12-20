/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommBalancedTensor
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

/-!
# Open invariant quotients of compact representations

The finite stages of a compact left `R`-module with a continuous `G`-action
are indexed by its open invariant submodules, ordered by inclusion.
`Index.quotient` gives the coefficient quotient at each stage.

The relation submodule for compact coinvariants is the closure of the left
`R`-span of all differences `g • m - m`.
-/

@[expose] public section
open CategoryTheory
noncomputable section
universe u

namespace NoncommCompactTensor
variable (R G : Type u) [Ring R] [Finite R]
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (M : NoncommCompactRepresentation.Cat R G)

/-- Actual open invariant LEFT submodules of the compact coefficient. -/
structure Index where
  submodule : Submodule R M.obj.V.toModule
  isOpen : IsOpen (submodule : Set M.obj.V.toModule)
  stable : ∀ g : G, submodule ≤ submodule.comap
    (show M.obj.V.toModule →L[R] M.obj.V.toModule from (M.obj.ρ g).asHom).toLinearMap

namespace Index
variable {R G M}

instance : Preorder (Index R G M) where
  le U V := U.submodule ≤ V.submodule
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans

/-- The finite coefficient quotient at an actual open invariant submodule. -/
abbrev quotient (U : Index R G M) := M.obj.V.toModule ⧸ U.submodule

end Index

/-- The closed geometric relation submodule of the original compact module. -/
def relations : Submodule R M.obj.V.toModule :=
  (Submodule.span R (Set.range (fun gm : G × M.obj.V.toModule ↦
    (show _ →L[R] _ from (M.obj.ρ gm.1).asHom) gm.2 - gm.2))).topologicalClosure

end NoncommCompactTensor
