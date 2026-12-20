/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.FiniteContinuousSpan
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.Single

/-!
# Finite invariant spans in a three-term complex

For a short complex of discrete modules with a continuous action of a compact group,
degree-zero cohomology is the kernel of the first differential and degree-two
cohomology is the cokernel of the second. Over a finite ring, if the degree-two
cohomology is finite, the chosen representatives of its classes span a finite
invariant submodule in the top term. Each vector in that submodule that is a boundary
admits a chosen lift to the middle term.

The module also places the three terms in degrees zero through two and extends them
by zero in higher degrees.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Action.ModuleCat
open scoped ZeroObject
noncomputable section
universe u v

namespace FiniteThreeTermModel
variable (R : Type u) [Ring R] [Finite R]
variable (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable (S : ShortComplex (DiscreteModuleCat R G))

/-- Concrete bottom cohomology of the three-term truncation. -/
abbrev H0 := LinearMap.ker S.f.hom.hom.hom

/-- Concrete top cohomology of the three-term truncation. -/
abbrev H2 := S.X₃.obj.V ⧸ LinearMap.range S.g.hom.hom.hom

/-- Start with actual representatives of all top cohomology classes. -/
def topGenerators : Set S.X₃.obj.V := Set.range (fun z : H2 R G S ↦ Quotient.out z)

/-- The top representative has exactly the prescribed cohomology class. -/
theorem topRepresentative_spec (z : H2 R G S) :
    (LinearMap.range S.g.hom.hom.hom).mkQ (Quotient.out z) = z := Quotient.out_eq z

/-- The top finite stage is its explicit invariant span. -/
abbrev top := FiniteContinuousSpan.span R G S.X₃ (topGenerators R G S)

/-- The finite top stage vectors that are genuine boundaries in S. -/
abbrev TopBoundary := {x : top R G S // x.val ∈ LinearMap.range S.g.hom.hom.hom}

/-- Choose preimages ONLY of specified boundary vectors. -/
def topLift (x : TopBoundary R G S) : S.X₂.obj.V := Classical.choose x.property

/-- This is the specification of the selected boundary preimage. -/
theorem topLift_spec (x : TopBoundary R G S) :
    S.g.hom.hom.hom (topLift R G S x) = x.val.val := Classical.choose_spec x.property

instance top_finite [Finite (H2 R G S)] : Finite (top R G S) :=
  FiniteContinuousSpan.finite R G S.X₃ _ (Set.finite_range _)

/-- Realize this short complex in degrees 0,1,2 with genuine zero extension. -/
def terms : ℕ → DiscreteModuleCat R G
  | 0 => S.X₁
  | 1 => S.X₂
  | 2 => S.X₃
  | _ + 3 => 0

/-- The only nonzero differentials are the original two maps. -/
def differential : ∀ n : ℕ, terms R G S n ⟶ terms R G S (n + 1)
  | 0 => S.f
  | 1 => S.g
  | _ + 2 => 0

end FiniteThreeTermModel
