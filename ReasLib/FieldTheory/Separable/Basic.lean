/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/FieldTheory/Separable.lean
  StacksCore/FieldTheory/SeparableClosure.lean
-/

module

public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.Separable
import ReasLib.Tactic.StacksAttribute

/-! # Separability of elements, images and normal closures
-/

@[expose] public section

add_to_stacks 09H0 "first part" Polynomial.separable_iff_derivative_ne_zero

add_to_stacks 030M "First part of 1" separableClosure.isGalois
add_to_stacks 09H9 "Combine with 09HA, which is covered by `Field.finSepDegree_eq_finrank_iff` and
  `Field.finSepDegree_le_finrank`. Also use `Algebra.IsSeparable.trans` to transfer the separability
  conditions." IntermediateField.isSeparable_adjoin_iff_isSeparable
add_to_stacks 030L "1, Nat-valued version" Field.finSepDegree
add_to_stacks 030L "2, Nat-valued version" Field.finInsepDegree

open Polynomial

/-- **Stacks 09H0** (second part).
If a field `K` admits an irreducible polynomial that is not separable, then `K` has prime
characteristic: there is a prime `p` with `CharP K p`. -/
@[stacks 09H0 "second part"]
theorem charP_prime_of_not_separable
    {K : Type*} [Field K] {f : K[X]} (hfi : Irreducible f) (hfs : ¬f.Separable) :
    ∃ p, p.Prime ∧ CharP K p := by
  suffices ¬CharZero K by grind [CharP.exists', Fact.out]
  rintro _
  exact hfs hfi.separable

namespace IsSeparable

/-- An element of `S` in the image of `algebraMap R S` is separable over `R`. -/
@[simp]
theorem algebraMap {R : Type*} (S : Type*) [CommRing R] [Ring S] [Algebra R S] (r : R) :
    IsSeparable R (algebraMap R S r) := by
  have hm : (minpoly R (Algebra.algebraMap R S r)).Monic := minpoly.monic isIntegral_algebraMap
  have h := minpoly.min R (Algebra.algebraMap R S r) (monic_X_sub_C r) (by simp)
  replace h : _ ≤ 1 := natDegree_le_of_degree_le <| h.trans (degree_X_sub_C_le r)
  rw [Nat.le_one_iff_eq_zero_or_eq_one] at h
  unfold IsSeparable
  obtain h | h := h
  · rw [eq_one_of_monic_natDegree_zero hm h]
    exact separable_one
  · rw [hm.eq_X_add_C h]
    exact separable_X_add_C _

/-- `0` is separable over `R`. -/
@[simp]
theorem zero (R S : Type*) [CommRing R] [Ring S] [Algebra R S] : IsSeparable R (0 : S) := by
  convert algebraMap S (0 : R); simp

/-- `1` is separable over `R`. -/
@[simp]
theorem one (R S : Type*) [CommRing R] [Ring S] [Algebra R S] : IsSeparable R (1 : S) := by
  convert algebraMap S (1 : R); simp

/-- If `S` is a subsingleton, every element is separable over `R`. -/
@[simp]
theorem of_subsingleton (R : Type*) {S : Type*} [CommRing R] [Ring S] [Algebra R S]
    [Subsingleton S] (x : S) : IsSeparable R x := by simp [Subsingleton.elim x 0]

/-- If `R` is a subsingleton, every element of `S` is separable over `R`. -/
@[simp]
theorem of_subsingleton' (R : Type*) {S : Type*} [CommRing R] [Ring S] [Algebra R S]
    [Subsingleton R] (x : S) : IsSeparable R x := by
  have := MulActionWithZero.subsingleton R S
  simp [Subsingleton.elim x 0]

/-- Adding an element of the base field to a separable element yields a separable element. -/
@[simp]
theorem add_algebraMap {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    {x : A} (hx : IsSeparable K x) (b : K) : IsSeparable K (x + Algebra.algebraMap K A b) := by
  rw [IsSeparable, Separable] at hx
  convert hx.map (Polynomial.compRingHom (X - C b))
  simp [IsSeparable, minpoly.add_algebraMap, Separable, derivative_comp]

end IsSeparable

/-- The image of an `F`-algebra map `f : K →ₐ[F] L` from a separable extension `K/F` is
itself separable over `F`. -/
instance AlgHom.isSeparable_fieldRange (F K L : Type*) [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L]
    [Algebra.IsSeparable F K] (f : K →ₐ[F] L) : Algebra.IsSeparable F f.fieldRange :=
  AlgEquiv.Algebra.isSeparable (AlgEquiv.ofInjectiveField f)
