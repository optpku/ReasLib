/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Group.Prod.Exact
public import stacks_project.Chap10.Example_10_55_5.ProjectiveClutching.VectorPresentation

@[expose] public section

noncomputable section

universe u v w

section

variable (k : Type u) [Field k]

local notation "R" => Polynomial.equalEndpoint k

/-- Helper for Chap10 Example 10 55 5: an invertible submodule unit has a product
with its inverse whose endpoint value at `0` is nonzero. -/
theorem equalEndpointInvertibleSubmoduleUnit_exists_mul_eval_zero_ne_zero
    (I : (Submodule R (equalEndpointPolynomialMulModule k))ˣ) :
    ∃ x : equalEndpointPolynomialMulModule k,
      x ∈ (I : Submodule R (equalEndpointPolynomialMulModule k)) ∧
      ∃ y : equalEndpointPolynomialMulModule k,
        y ∈ ((I⁻¹ : (Submodule R (equalEndpointPolynomialMulModule k))ˣ) :
          Submodule R (equalEndpointPolynomialMulModule k)) ∧
        Polynomial.eval 0
          (equalEndpointPolynomialMulModule.toPolynomial k (x * y)) ≠ 0 := by
  classical
  let A := equalEndpointPolynomialMulModule k
  by_contra hnone
  have hall :
      ∀ x : A, x ∈ (I : Submodule R A) →
        ∀ y : A, y ∈ ((I⁻¹ : (Submodule R A)ˣ) : Submodule R A) →
          Polynomial.eval 0 (equalEndpointPolynomialMulModule.toPolynomial k (x * y)) = 0 := by
    intro x hx y hy
    by_contra hxy
    exact hnone ⟨x, hx, y, hy, hxy⟩
  have hone_one : (1 : A) ∈ (1 : Submodule R A) := by
    -- The unit submodule contains the algebraic unit of the normalization owner.
    refine (Submodule.mem_one).mpr ?_
    refine ⟨1, ?_⟩
    simp
  have hone :
      (1 : A) ∈
        (I : Submodule R A) *
          (((I⁻¹ : (Submodule R A)ˣ) : Submodule R A)) := by
    simpa [I.mul_inv] using hone_one
  have hzero :
      Polynomial.eval 0 (equalEndpointPolynomialMulModule.toPolynomial k (1 : A)) = 0 := by
    -- If every product generator vanished at the endpoint, additivity over the product
    -- submodule would force the unit product to vanish there as well.
    exact Submodule.mul_induction_on hone
      (fun x hx y hy => hall x hx y hy)
      (fun z w hz hw => by
        have htoadd :
            equalEndpointPolynomialMulModule.toPolynomial k (z + w) =
              equalEndpointPolynomialMulModule.toPolynomial k z +
                equalEndpointPolynomialMulModule.toPolynomial k w := rfl
        rw [htoadd, Polynomial.eval_add, hz, hw, zero_add])
  have htoone :
      equalEndpointPolynomialMulModule.toPolynomial k (1 : A) = (1 : Polynomial k) := rfl
  have h10 : (1 : k) = 0 := by
    rw [htoone] at hzero
    simpa using hzero
  exact one_ne_zero h10

/-- Helper for Chap10 Example 10 55 5: two surjective additive homomorphisms from the same
source with the same kernel have an additive equivalence of targets that preserves representatives. -/
theorem addEquivOfSurjectiveWithSameKernel_apply_exists
    {A : Type u} {B : Type v} {C : Type w}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (q : B →+ A) (boundary : B →+ C)
    (hq : Function.Surjective q) (hboundary : Function.Surjective boundary)
    (hker : boundary.ker = q.ker) :
    ∃ e : A ≃+ C, ∀ b : B, e (q b) = boundary b := by
  -- Compare both targets with the same quotient of the source, keeping the quotient
  -- representative computation available for the endpoint-boundary adapters.
  let eqLeft : B ⧸ q.ker ≃+ A :=
    QuotientAddGroup.liftEquiv q.ker hq rfl
  let eqKernel : B ⧸ q.ker ≃+ B ⧸ boundary.ker :=
    QuotientAddGroup.quotientAddEquivOfEq hker.symm
  let eqRight : B ⧸ boundary.ker ≃+ C :=
    QuotientAddGroup.liftEquiv boundary.ker hboundary rfl
  let e : A ≃+ C := eqLeft.symm.trans (eqKernel.trans eqRight)
  refine ⟨e, ?_⟩
  intro b
  have hleft : eqLeft.symm (q b) = (b : B ⧸ q.ker) := by
    -- The first quotient isomorphism sends the class of `b` to `q b`, so its inverse sends
    -- `q b` back to that class.
    apply eqLeft.injective
    simp [eqLeft]
  calc
    e (q b) = eqRight (eqKernel (eqLeft.symm (q b))) := rfl
    _ = eqRight (eqKernel (b : B ⧸ q.ker)) := by rw [hleft]
    _ = boundary b := by simp [eqKernel, eqRight]

end
