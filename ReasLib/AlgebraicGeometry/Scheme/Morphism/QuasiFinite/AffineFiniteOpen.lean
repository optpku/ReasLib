/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.Etale.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Restrict
public import ReasLib.AlgebraicGeometry.Scheme.Etale.Neighborhood

/-!
# The affine finite-open bridge

The ring-theoretic data supplier is the proved native lemma 00UJ.  The selected
open, its point, and both directions of the residue equivalence are constructed
from those data.  This file concerns an ordinary distinguished fibre only.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.Scheme.QuasiFinite.AffineFiniteOpen

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

/-- The affine structure morphism, with the same tensor order as native 00UJ. -/
abbrev baseMap : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R) :=
  AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap R S))

/-- A finite open in the affine base change, including the actual residue inverse.
The fibre condition is an ordinary point-fibre condition. -/
structure Data (p : PrimeSpectrum R) (q : PrimeSpectrum S) where
  N : EtaleNeighborhood.Elementary (Spec (CommRingCat.of R)) p
  V : (pullback (baseMap (R := R) (S := S)) N.obj.toEtale.hom).Opens
  v : V
  finite : IsFinite (V.ι ≫ pullback.snd _ _)
  pV_point : (V.ι ≫ pullback.snd _ _) v = N.obj.point
  qV_point : (V.ι ≫ pullback.fst _ _) v = q
  singleton : ∀ w : V, (V.ι ≫ pullback.snd _ _) w = N.obj.point ↔ w = v
  residueEquiv : V.toScheme.residueField v ≃+* q.asIdeal.ResidueField
  residueEquiv_symm_apply : ∀ a : q.asIdeal.ResidueField,
    residueEquiv.symm a =
      (V.ι ≫ pullback.fst _ _).residueFieldMap v
        (((Spec (CommRingCat.of S)).residueFieldCongr qV_point).inv
          ((Scheme.Spec.residueFieldIso (CommRingCat.of S) q).inv a))

/-- The inverse here is supplied by the *proved* bijectivity in native 00UJ. -/
def baseResidueEquiv (p : Ideal R) [p.IsPrime]
    {Rprime : Type u} [CommRing Rprime] [Algebra R Rprime]
    (P : Ideal Rprime) [P.IsPrime] [P.LiesOver p]
    (h : Function.Bijective
      (Ideal.ResidueField.mapₐ p P (Algebra.ofId R Rprime) (P.over_def p))) :
    p.ResidueField ≃ₐ[R] P.ResidueField :=
  AlgEquiv.ofBijective
    (Ideal.ResidueField.mapₐ p P (Algebra.ofId R Rprime) (P.over_def p)) h

/-- Evaluation of the tensor product in `κ(q)`.  On the left factor it is
`Rprime → κ(P) → κ(p) → κ(q)`; on the right it is the canonical residue map. -/
def tensorEvaluation (p : PrimeSpectrum R) (q : PrimeSpectrum S)
    [q.asIdeal.LiesOver p.asIdeal]
    {Rprime : Type u} [CommRing Rprime] [Algebra R Rprime]
    (P : Ideal Rprime) [P.IsPrime] [P.LiesOver p.asIdeal]
    (hbij : Function.Bijective
      (Ideal.ResidueField.mapₐ p.asIdeal P (Algebra.ofId R Rprime)
        (P.over_def p.asIdeal))) :
    Rprime ⊗[R] S →ₐ[R] q.asIdeal.ResidueField :=
  Algebra.TensorProduct.lift
    ((Ideal.ResidueField.mapₐ p.asIdeal q.asIdeal (Algebra.ofId R S)
        (q.asIdeal.over_def p.asIdeal)).comp
      ((baseResidueEquiv p.asIdeal P hbij).symm.toAlgHom.comp
        (IsScalarTower.toAlgHom R Rprime P.ResidueField)))
    (IsScalarTower.toAlgHom R S q.asIdeal.ResidueField)
    (fun _ _ ↦ Commute.all _ _)

/-- Both functions are actual residue lifts.  No inverse is obtained from a
new surjectivity or isomorphism assertion. -/
def tensorResidueEquiv (p : PrimeSpectrum R) (q : PrimeSpectrum S)
    [q.asIdeal.LiesOver p.asIdeal]
    {Rprime : Type u} [CommRing Rprime] [Algebra R Rprime]
    (P : Ideal Rprime) [P.IsPrime] [P.LiesOver p.asIdeal]
    (Pprime : Ideal (Rprime ⊗[R] S)) [Pprime.IsPrime] [Pprime.LiesOver P]
    (hPprimeq : Pprime.comap Algebra.TensorProduct.includeRight.toRingHom = q.asIdeal)
    (hbij : Function.Bijective
      (Ideal.ResidueField.mapₐ p.asIdeal P (Algebra.ofId R Rprime)
        (P.over_def p.asIdeal))) :
    Pprime.ResidueField ≃+* q.asIdeal.ResidueField := by
  let ev := tensorEvaluation p q P hbij
  let ep := baseResidueEquiv p.asIdeal P hbij
  let pq := Ideal.ResidueField.mapₐ p.asIdeal q.asIdeal (Algebra.ofId R S)
    (q.asIdeal.over_def p.asIdeal)
  have ev_right (s : S) :
      ev (Algebra.TensorProduct.includeRight s) =
        algebraMap S q.asIdeal.ResidueField s := by
    simp [ev, tensorEvaluation]
  have ev_left (r : Rprime) :
      ev (algebraMap Rprime (Rprime ⊗[R] S) r) =
        pq (ep.symm (algebraMap Rprime P.ResidueField r)) := by
    simp [ev, tensorEvaluation, ep, pq]
  let K := RingHom.ker ev.toRingHom
  letI : K.IsPrime := RingHom.ker_isPrime ev.toRingHom
  have hKright : K.comap Algebra.TensorProduct.includeRight.toRingHom = q.asIdeal := by
    ext s
    change ev (Algebra.TensorProduct.includeRight s) = 0 ↔ s ∈ q.asIdeal
    rw [ev_right]
    exact Ideal.algebraMap_residueField_eq_zero
  have hKleft : P = K.comap (algebraMap Rprime (Rprime ⊗[R] S)) := by
    ext r
    change r ∈ P ↔ ev (algebraMap Rprime (Rprime ⊗[R] S) r) = 0
    rw [ev_left]
    constructor
    · intro hr
      rw [Ideal.algebraMap_residueField_eq_zero.mpr hr, map_zero, map_zero]
    · intro hr
      have h₁ : ep.symm (algebraMap Rprime P.ResidueField r) = 0 :=
        pq.injective (hr.trans (map_zero pq).symm)
      have h₂ : algebraMap Rprime P.ResidueField r = 0 :=
        ep.symm.injective (h₁.trans (map_zero ep.symm).symm)
      exact Ideal.algebraMap_residueField_eq_zero.mp h₂
  letI : K.LiesOver P := ⟨hKleft⟩
  have hkernel : K = Pprime :=
    Ideal.eq_of_comap_eq_comap_of_bijective_residueFieldMap hbij K Pprime
      (hKright.trans hPprimeq.symm)
  have hkill : Pprime ≤ RingHom.ker ev.toRingHom := by
    exact le_of_eq hkernel.symm
  have hunits : Pprime.primeCompl ≤
      (IsUnit.submonoid q.asIdeal.ResidueField).comap ev.toRingHom := by
    intro x hx
    change IsUnit (ev x)
    apply isUnit_iff_ne_zero.mpr
    intro hz
    apply hx
    rw [← hkernel]
    exact hz
  let forward : Pprime.ResidueField →+* q.asIdeal.ResidueField :=
    Ideal.ResidueField.lift Pprime ev.toRingHom hkill hunits
  let backward : q.asIdeal.ResidueField →+* Pprime.ResidueField :=
    Ideal.ResidueField.map q.asIdeal Pprime
      Algebra.TensorProduct.includeRight.toRingHom hPprimeq.symm
  have forward_backward : forward.comp backward = RingHom.id _ := by
    apply Ideal.ResidueField.ringHom_ext
    ext s
    change forward (backward (algebraMap S q.asIdeal.ResidueField s)) =
      algebraMap S q.asIdeal.ResidueField s
    simp only [backward, Ideal.ResidueField.map_algebraMap, forward,
      Ideal.ResidueField.lift_algebraMap]
    exact ev_right s
  have backward_forward : ∀ a : Pprime.ResidueField, backward (forward a) = a := by
    intro a
    apply forward.injective
    exact congrArg (fun f : q.asIdeal.ResidueField →+* q.asIdeal.ResidueField ↦ f (forward a))
      forward_backward
  exact
    { toFun := forward
      invFun := backward
      left_inv := backward_forward
      right_inv := fun a ↦
        congrArg (fun f : q.asIdeal.ResidueField →+* q.asIdeal.ResidueField ↦ f a)
          forward_backward
      map_mul' := forward.map_mul
      map_add' := forward.map_add }

end AlgebraicGeometry.Scheme.QuasiFinite.AffineFiniteOpen
