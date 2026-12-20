/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.FiniteCompactInput
public import ReasLib.CategoryTheory.Action.ModuleCat.OpenStabilizer.DerivedInvariants
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import ReasLib.Algebra.Homology.CochainComplex.FiniteProjective.Trace
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect
public import ReasLib.Topology.Algebra.Category.ProfiniteGrp.DegreeExtension

/-!
# Continuous homology for profinite degree extensions

Specialize the actual compact residual construction to the literal kernel of
the supplied degree map. Frobenius is the residual image of hatZOne, rather
than an unsupported equivariant endomorphism of the restricted representation.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Action.ModuleCat
open scoped Ring
noncomputable section
universe u v

namespace ProfiniteGrp.ContinuousTrace

variable (S : DegreeExtension.{u})

/-- The inclusion used in the residual construction has precisely the degree-map kernel. -/
theorem kernel_exact : MonoidHom.range S.inl.toMonoidHom =
    MonoidHom.ker S.deg.hom.toMonoidHom := by
  ext γ
  constructor
  · rintro ⟨g, rfl⟩
    exact g.property
  · intro h
    exact ⟨⟨γ, h⟩, rfl⟩

variable {Λ : Type u} [Ring Λ] [Finite Λ]
variable (M : DiscreteModuleCat Λ S.middle) [Module.Finite Λ M.obj.V]

/-- Concrete coefficient endomorphism of an arithmetic group element. -/
def smulEnd {A : Type v} [Ring A] (N : DiscreteModuleCat A S.middle) (γ : S.middle) :
    Module.End A N.obj.V := (N.obj.ρ γ).asHom.hom

/-- The conjugacy class of the nth power, using the existing quotient representative. -/
def powClass (c : ConjClasses S.middle) (n : ℕ) : ConjClasses S.middle :=
  ConjClasses.mk (Quotient.out c ^ n)

/-- Noncommutative finite-projective trace on the original coefficient representation. -/
def conjClassTrace {A : Type v} [Ring A] (N : DiscreteModuleCat A S.middle)
    [Module.Finite A N.obj.V] [Module.Projective A N.obj.V] (c : ConjClasses S.middle) : A♮ :=
  LinearMap.FiniteProjective.traceNatural (smulEnd S N (Quotient.out c))

end ProfiniteGrp.ContinuousTrace
