/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.NatIso
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import ReasLib.Algebra.Category.CommAlgCat.TopologicallyFiniteType.InverseLimit
public import ReasLib.RingTheory.AdicAlgebraSystem.BaseChange
public import ReasLib.Algebra.Category.CommAlgCat.TopologicallyFiniteType.BaseChange.Maps

/-!
# Comparison of systems and completed base change

A ring map carrying a positive power of the first ideal into the second induces
base change of adic systems and completed tensor products. The stagewise tensor
and completion comparisons give a natural isomorphism commuting with passage
to quotient systems, and inverse limits transport this comparison when both
ideals are finitely generated.
-/

@[expose] public section

open CategoryTheory
open Algebra.TopologicallyFiniteType
open scoped TensorProduct

noncomputable section

universe u

variable {A1 A2 : Type u} [CommRing A1] [CommRing A2] [Algebra A1 A2]

namespace CommAlgCat.TopologicallyFiniteType

open AdicAlgebraSystem (baseChangeHom stretchIndex tensorOverIncludeLeft
  tensorOverIncludeRight tensorOverLift stageAlgebraMap)

/-- The systems-base-change form of the completed-base-change containment. -/
private theorem map_pow_le_of_map_pow (I1 : Ideal A1) (I2 : Ideal A2) {c : ℕ}
    (hI : I1.map (algebraMap A1 A2) ^ c ≤ I2) :
    Ideal.map (algebraMap A1 A2) (I1 ^ c) ≤ I2 := by
  simpa only [Ideal.map_pow] using hI

/-- The extended power `I1 ^ (c * n) B` lands in the comap of `I2 ^ n` along
`includeLeftToCompletion`. -/
private theorem stageCompareLeft_le_comap (I1 : Ideal A1) (I2 : Ideal A2) {c : ℕ}
    (hc : 1 ≤ c) (hI : I1.map (algebraMap A1 A2) ^ c ≤ I2)
    (B : Type u) [CommRing B] [Algebra A1 B] (n : ℕ+) :
    (I1 ^ (stretchIndex hc n : ℕ)).map (algebraMap A1 B) ≤
      ((I2 ^ (n : ℕ)).map (algebraMap A2 (completedBaseChange A1 I2 B))).comap
        (includeLeftToCompletion I2 B) := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, includeLeftToCompletion_comp,
    ← Ideal.map_map]
  exact Ideal.map_mono (AdicAlgebraSystem.map_pow_le (algebraMap A1 A2) I1 I2 hc
    (by exact map_pow_le_of_map_pow I1 I2 hI) n)

private def quotientTensorOverEquiv {R B D : Type u}
    [CommRing R] [CommRing B] [CommRing D] [Algebra R B] [Algebra R D]
    (I : Ideal R) (g : R ⧸ I →+* D) (hg : g.comp (Ideal.Quotient.mk I) = algebraMap R D) :
    AdicAlgebraSystem.tensorOver (Ideal.quotientMap (I.map (algebraMap R B))
        (algebraMap R B) Ideal.le_comap_map) g ≃+*
      B ⊗[R] D := by
  let f := Ideal.quotientMap (I.map (algebraMap R B)) (algebraMap R B) Ideal.le_comap_map
  let h : B ⧸ I.map (algebraMap R B) →+* B ⊗[R] D :=
    Ideal.Quotient.lift _ Algebra.TensorProduct.includeLeftRingHom (by
      intro b hb
      have hle : I.map (algebraMap R B) ≤
          RingHom.ker (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[R] D) := by
        rw [Ideal.map_le_iff_le_comap]
        intro a ha
        change Algebra.TensorProduct.includeLeftRingHom (algebraMap R B a) = 0
        have he := RingHom.congr_fun
          (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap (R := R) (A := B) (B := D)) a
        dsimp only [RingHom.comp_apply] at he
        rw [he]
        rw [← hg]
        change Algebra.TensorProduct.includeRight (g (Ideal.Quotient.mk I a)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero, map_zero]
      exact hle hb)
  let t := tensorOverLift f g h Algebra.TensorProduct.includeRight.toRingHom (by
    apply Ideal.Quotient.ringHom_ext
    ext a
    exact (RingHom.congr_fun
      (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap (R := R) (A := B) (B := D)) a).trans
      (congrArg (Algebra.TensorProduct.includeRight (R := R) (A := B))
        (RingHom.congr_fun hg a).symm))
  let left := (tensorOverIncludeLeft f g).comp (Ideal.Quotient.mk _)
  have hj : left.comp (algebraMap R B) = (tensorOverIncludeRight f g).comp (algebraMap R D) := by
      -- Local instance justification (noncanonical choice): balancing uses the explicit quotient structure map f.
      letI := f.toAlgebra
      -- Local instance justification (noncanonical choice): balancing uses the supplied scalar map g.
      letI := g.toAlgebra
      ext a
      have he := RingHom.congr_fun
        (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap (R := R ⧸ I)
          (A := B ⧸ I.map (algebraMap R B)) (B := D)) (Ideal.Quotient.mk I a)
      exact he.trans (congrArg (tensorOverIncludeRight f g) (RingHom.congr_fun hg a))
  -- Local instance justification (noncanonical choice): the target R-algebra is determined by the supplied left scalar map.
  letI := (left.comp (algebraMap R B)).toAlgebra
  let j : B ⊗[R] D →+* AdicAlgebraSystem.tensorOver f g :=
    (Algebra.TensorProduct.lift
      ({ left with commutes' := fun _ ↦ rfl } : B →ₐ[R] _)
      ({ tensorOverIncludeRight f g with
        commutes' := fun r ↦ (RingHom.congr_fun hj r).symm } : D →ₐ[R] _)
      (fun _ _ ↦ Commute.all _ _)).toRingHom
  have jl (b : B) : j (b ⊗ₜ[R] (1 : D)) = tensorOverIncludeLeft f g (Ideal.Quotient.mk _ b) := by
    change tensorOverIncludeLeft f g (Ideal.Quotient.mk _ b) * tensorOverIncludeRight f g 1 = _
    rw [map_one, mul_one]
  have jr (d : D) : j ((1 : B) ⊗ₜ[R] d) = tensorOverIncludeRight f g d := by
    change tensorOverIncludeLeft f g (Ideal.Quotient.mk _ 1) * tensorOverIncludeRight f g d = _
    rw [map_one, map_one, one_mul]
  have tl (b : B ⧸ I.map (algebraMap R B)) : t (tensorOverIncludeLeft f g b) = h b := by
    change h b * Algebra.TensorProduct.includeRight (1 : D) = _
    rw [map_one, mul_one]
  have tr (d : D) : t (tensorOverIncludeRight f g d) = Algebra.TensorProduct.includeRight d := by
    change h 1 * Algebra.TensorProduct.includeRight d = _
    rw [map_one, one_mul]
  refine RingEquiv.ofRingHom t j ?_ ?_
  · apply Algebra.TensorProduct.ringHom_ext
    · ext b
      change t (j (b ⊗ₜ[R] (1 : D))) = b ⊗ₜ[R] (1 : D)
      rw [jl, tl]
      rfl
    · ext d
      change t (j ((1 : B) ⊗ₜ[R] d)) = (1 : B) ⊗ₜ[R] d
      rw [jr, tr]
      rfl
  ·
    -- Local instance justification (noncanonical choice): tensor extensionality uses the explicit scalar map f.
    letI := f.toAlgebra
    -- Local instance justification (noncanonical choice): tensor extensionality uses the supplied scalar map g.
    letI := g.toAlgebra
    apply Algebra.TensorProduct.ringHom_ext
    · apply Ideal.Quotient.ringHom_ext
      ext b
      change j (t (tensorOverIncludeLeft f g (Ideal.Quotient.mk _ b))) = _
      rw [tl]
      exact jl b
    · ext d
      change j (t (tensorOverIncludeRight f g d)) = _
      rw [tr]
      exact jr d

private theorem quotientTensorOverEquiv_left {R B D : Type u}
    [CommRing R] [CommRing B] [CommRing D] [Algebra R B] [Algebra R D]
    (I : Ideal R) (g : R ⧸ I →+* D) (hg : g.comp (Ideal.Quotient.mk I) = algebraMap R D) (b : B) :
    quotientTensorOverEquiv I g hg
      (tensorOverIncludeLeft (Ideal.quotientMap (I.map (algebraMap R B))
        (algebraMap R B) Ideal.le_comap_map) g (Ideal.Quotient.mk _ b)) = b ⊗ₜ[R] (1 : D) := by
  change Algebra.TensorProduct.includeLeftRingHom b * Algebra.TensorProduct.includeRight (1 : D) = _
  rw [map_one, mul_one]
  rfl

private theorem quotientTensorOverEquiv_right {R B D : Type u}
    [CommRing R] [CommRing B] [CommRing D] [Algebra R B] [Algebra R D]
    (I : Ideal R) (g : R ⧸ I →+* D) (hg : g.comp (Ideal.Quotient.mk I) = algebraMap R D) (d : D) :
    quotientTensorOverEquiv (B := B) I g hg
      (tensorOverIncludeRight (Ideal.quotientMap (I.map (algebraMap R B))
        (algebraMap R B) Ideal.le_comap_map) g d) = (1 : B) ⊗ₜ[R] d := by
  have hz : ∀ b ∈ I.map (algebraMap R B),
      (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[R] D) b = 0 := by
    have hle : I.map (algebraMap R B) ≤
        RingHom.ker (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[R] D) := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      change Algebra.TensorProduct.includeLeftRingHom (algebraMap R B a) = 0
      have he := RingHom.congr_fun
        (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap (R := R) (A := B) (B := D)) a
      dsimp only [RingHom.comp_apply] at he
      rw [he, ← hg]
      change Algebra.TensorProduct.includeRight (g (Ideal.Quotient.mk I a)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero, map_zero]
    exact fun b hb ↦ hle hb
  change (Ideal.Quotient.lift (I.map (algebraMap R B))
    (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[R] D) hz) 1 *
      Algebra.TensorProduct.includeRight d = _
  rw [map_one, one_mul]
  rfl

private def completionQuotientEquiv {T : Type u} [CommRing T]
    (J : Ideal T) (hJ : J.FG) (n : ℕ) :
    T ⧸ J ^ n ≃+* AdicCompletion J T ⧸ (J ^ n).map (algebraMap T (AdicCompletion J T)) := by
  let f := (AdicCompletion.evalₐ J n).toRingHom
  have hk : RingHom.ker f = (J ^ n).map (algebraMap T (AdicCompletion J T)) := by
    ext x
    change AdicCompletion.evalₐ J n x = 0 ↔ _
    have h : (J ^ n • ⊤ : Ideal T) = J ^ n := by simp
    rw [show AdicCompletion.evalₐ J n x = 0 ↔ AdicCompletion.eval J T n x = 0 from
      (map_eq_zero_iff (Ideal.quotientEquivAlgOfEq T h)
        (Ideal.quotientEquivAlgOfEq T h).injective).trans Iff.rfl]
    change x ∈ (AdicCompletion.eval J T n).ker ↔ _
    rw [← AdicCompletion.pow_smul_top_eq_ker_eval hJ]
    rw [Ideal.smul_top_eq_map]
    rfl
  let e := RingHom.quotientKerEquivOfSurjective (AdicCompletion.surjective_evalₐ J n)
  exact (Ideal.quotientEquivAlgOfEq (AdicCompletion J T) hk.symm).toRingEquiv.trans e |>.symm

private theorem completionQuotientEquiv_mk {T : Type u} [CommRing T]
    (J : Ideal T) (hJ : J.FG) (n : ℕ) (x : T) :
    completionQuotientEquiv J hJ n (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (algebraMap T (AdicCompletion J T) x) := by
  apply (completionQuotientEquiv J hJ n).symm.injective
  rw [RingEquiv.symm_apply_apply]
  change Ideal.Quotient.mk (J ^ n) x = AdicCompletion.evalₐ J n (AdicCompletion.of J T x)
  exact (AdicCompletion.evalₐ_of J n x).symm

-- Local declaration justification (metaprogramming implementation): expose the
-- private quotient-system construction to the public object comparison.

-- Local declaration justification (metaprogramming implementation): the exposed
-- object comparison uses its private, concretely constructed quotient-system isomorphism.

end CommAlgCat.TopologicallyFiniteType
