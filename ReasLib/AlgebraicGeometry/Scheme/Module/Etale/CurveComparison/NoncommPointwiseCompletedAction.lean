/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RepresentationTheory.CompletedGroupRing.Basic
public import Mathlib.Topology.Algebra.ClopenNhdofOne
public import ReasLib.CategoryTheory.Action.ModuleCat.OpenStabilizer.Definition

/-!
# Pointwise evaluation of completed group ring scalars

In a discrete representation of a compact group, each vector has an open
stabilizer whose normal core is open. To evaluate a completed group ring
element on a vector, project to the group algebra of the quotient by that
core and take the left-coefficient sum over the vector's orbit.

The kernel of this projection annihilates the vector, giving the pointwise
continuity condition for discrete coefficients.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Action.ModuleCat
open scoped MonoidAlgebra

noncomputable section

universe u v

namespace NoncommPointwiseCompletedAction

variable (Λ : Type u) [Ring Λ]
variable (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The actual open stabilizer of this vector. -/
def stabilizer (M : DiscreteModuleCat Λ G) (m : M.obj.V) : OpenSubgroup G :=
  ⟨MulAction.stabilizer G m, M.property m⟩

/-- The normal core is open because an open subgroup of a compact group has
finite index. This is a pointwise construction, not a whole-action kernel. -/
def core [CompactSpace G] (M : DiscreteModuleCat Λ G) (m : M.obj.V) :
    OpenNormalSubgroup G := by
  let H := stabilizer Λ G M m
  -- Local instance justification (proof-local temporary data): the stabilizer of this vector has finite index, supplying openness of its normal core.
  letI : Subgroup.FiniteIndex H.toSubgroup := H.finiteIndex_of_finite_quotient
  exact
    { toOpenSubgroup :=
        { toSubgroup := H.toSubgroup.normalCore
          isOpen' := Subgroup.isOpen_of_isClosed_of_finiteIndex _
            (H.toSubgroup.normalCore_isClosed H.isClosed) }
      isNormal' := inferInstance }

/-- The normal core of a vector stabilizer fixes that vector. -/
theorem core_fixes [CompactSpace G] (M : DiscreteModuleCat Λ G) (m : M.obj.V)
    (g : G) (hg : g ∈ core Λ G M m) : (M.obj.ρ g).asHom m = m := by
  exact (stabilizer Λ G M m).toSubgroup.normalCore_le hg

/-- The finite-quotient orbit value. It is independent of the representative
whenever N fixes m; that condition is recorded in the following theorem. -/
def orbit (M : DiscreteModuleCat Λ G) (N : OpenNormalSubgroup G)
    (m : M.obj.V) (q : G ⧸ N.toSubgroup) : M.obj.V :=
  (M.obj.ρ (Quotient.out q)).asHom m

/-- Apply a group-algebra coefficient at a normal subgroup fixing m. -/
def atLevel (M : DiscreteModuleCat Λ G) (N : OpenNormalSubgroup G)
    (r : completedGroupRing Λ G) (m : M.obj.V) : M.obj.V :=
  (completedGroupRing.π Λ G N r).coeff.sum fun q a ↦ a • orbit Λ G M N m q

/-- Evaluate a completed scalar at the normal core of the vector's stabilizer. -/
def scalar [CompactSpace G] (M : DiscreteModuleCat Λ G)
    (r : completedGroupRing Λ G) (m : M.obj.V) : M.obj.V :=
  atLevel Λ G M (core Λ G M m) r m

/-- The underlying vectors, viewed with their specified pointwise completed action. -/
def Carrier (M : DiscreteModuleCat Λ G) := M.obj.V

/-- The carrier keeps the original additive group. -/
instance (M : DiscreteModuleCat Λ G) : AddCommGroup (Carrier Λ G M) :=
  inferInstanceAs (AddCommGroup M.obj.V)

/-- Each vector is killed by the kernel of one finite-quotient projection.
This is the requisite continuity property for the inverse-limit ring topology
when the coefficient ring and module carriers are discrete. -/
theorem projection_kernel_annihilates [CompactSpace G] (M : DiscreteModuleCat Λ G)
    (m : M.obj.V) (r : completedGroupRing Λ G)
    (h : completedGroupRing.π Λ G (core Λ G M m) r = 0) :
    scalar Λ G M r m = 0 := by
  simp [scalar, atLevel, h]

end NoncommPointwiseCompletedAction
