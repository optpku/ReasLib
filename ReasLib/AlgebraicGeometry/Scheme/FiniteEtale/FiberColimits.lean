/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.Fiber
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.Colimits
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Finite colimits of geometric fibres

Disjoint-union branches are read through the native scheme coproduct. Quotient
representatives are lifted through the actual affine equalizer inclusion using
integral lying-over and the native separably-closed étale lifting construction.
-/

@[expose] public section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section
universe u

namespace AlgebraicGeometry.Scheme.FiniteEtale

variable {X : Scheme.{u}} {K : Type u} [Field K] [IsAlgClosed K]
variable (point : Spec (.of K) ⟶ X)

namespace FiberColimits

section Coproduct

variable {ι : Type u} [Finite ι] (Y : ι → FiniteEtale X)

/-- Read the actual disjoint-union branch of a geometric point. -/
def branch (t : (fiber point).obj (coproduct Y)) : ι :=
  ((AlgebraicGeometry.sigmaMk (fun i ↦ (Y i).left)).symm (t.left (default : Spec (.of K)))).1

/-- The one-point source lies in the branch determined by its underlying point. -/
theorem branch_range (t : (fiber point).obj (coproduct Y)) :
    Set.range t.left ⊆ Set.range (Sigma.ι (fun i ↦ (Y i).left) (branch point Y t)) := by
  rintro x ⟨z, rfl⟩
  change Spec (.of K) at z
  have hz : z = (default : Spec (.of K)) := Subsingleton.elim _ _
  subst z
  let p := (AlgebraicGeometry.sigmaMk (fun i ↦ (Y i).left)).symm (t.left (default : Spec (.of K)))
  exact ⟨p.2, by
    change Sigma.ι (fun i ↦ (Y i).left) p.1 p.2 = t.left (default : Spec (.of K))
    rw [← AlgebraicGeometry.sigmaMk_mk]
    exact (AlgebraicGeometry.sigmaMk (fun i ↦ (Y i).left)).apply_symm_apply _⟩

end Coproduct

namespace Coequalizer

variable {Z Y : FiniteEtale X} (a b : Z ⟶ Y)

/-- Select a base affine chart by its actual cover-index operation. -/
def affineIndex : X.affineOpens :=
  X.directedAffineCover.idx (point default)

end Coequalizer

end FiberColimits

end AlgebraicGeometry.Scheme.FiniteEtale
