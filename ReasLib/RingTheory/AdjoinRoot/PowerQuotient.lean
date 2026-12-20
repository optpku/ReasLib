/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.Polynomial.HenselLift
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import ReasLib.RingTheory.AdjoinRoot.TruncatedPolynomial
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GroupWithZero.Action.Units
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.IsAdjoinRoot

/-!
# Quotients by powers of separable irreducible polynomials

Let `P` be an irreducible polynomial over a field `𝕜` with nonzero derivative.
For `k ≥ 1`, a Hensel lift of the root of `P` gives a `𝕜`-algebra section of
reduction from `𝕜[X]/(P ^ k)` to `𝕜[X]/(P)`.

With a compatible `𝕜[X]/(P)`-algebra structure, the map from the truncated
polynomial algebra `(𝕜[X]/(P))[Y]/(Y ^ k)` sending `Y` to the class of `P`
is an algebra isomorphism. The powers of this class through degree `k - 1`
are linearly independent, and both algebras have dimension `k` over `𝕜[X]/(P)`.

For fixed `k`, two such power quotients are isomorphic as rings, or as
`𝕜`-algebras, exactly when their residue fields are isomorphic in the
respective category.
-/

public section

open Polynomial

namespace AdjoinRoot

open scoped BigOperators

variable {𝕜 : Type*} [Field 𝕜]

/-- If `P` is irreducible and `P' ≠ 0`, then the class of `P'` in `𝕜[X]/(P)` is nonzero. -/
lemma mk_derivative_ne_zero_of_irreducible
    (P : Polynomial 𝕜) (hP : Irreducible P) (hP' : P.derivative ≠ 0) :
    AdjoinRoot.mk P P.derivative ≠ (0 : AdjoinRoot P) := by
  intro hz
  have hdiv := (mk_eq_zero (f := P)).1 hz
  have hdeg : P.natDegree ≠ 0 := by
    intro h
    have hd := degree_pos_of_irreducible hP
    rw [degree_eq_natDegree hP.ne_zero, h] at hd
    exact (lt_irrefl 0) hd
  exact (not_lt_of_ge (natDegree_le_of_dvd hdiv hP')) (natDegree_derivative_lt hdeg)

/--
Evaluating a polynomial `p` at `mk f U` in `AdjoinRoot f`
corresponds to taking `p.comp U` modulo `f`.
-/
lemma aeval_mk_eq_mk_comp (f U p : Polynomial 𝕜) :
    (aeval (AdjoinRoot.mk f U)) p = AdjoinRoot.mk f (p.comp U) := by
  rw [← aeval_eq U, ← aeval_comp, aeval_eq]

/-- If `P ∣ U - X`, then composing a polynomial with `U` does not change its class in `𝕜[X]/(P)`. -/
lemma mk_comp_eq_mk_of_dvd_sub
    (P f U : Polynomial 𝕜) (hUX : P ∣ (U - X)) :
    AdjoinRoot.mk P (f.comp U) = AdjoinRoot.mk P f := by
  rw [← aeval_mk_eq_mk_comp, (mk_eq_mk (f := P)).2 hUX, mk_X, aeval_eq]

/-- At positive index `k`, composing `P` with the partial correction sum through stage `k - 1`
gives `R (k - 1) * P ^ k`. -/
private lemma comp_lift_sum_pred_eq_mul_pow (P : Polynomial 𝕜) (Q R : ℕ → Polynomial 𝕜) (k : ℕ) (hk : 1 ≤ k)
    (hQR :
      ∀ n : ℕ,
        P.comp (X + ∑ i ∈ Finset.range n, Q (i + 1) * P ^ (i + 1)) = R n * P ^ (n + 1)) :
    P.comp (X + ∑ i ∈ Finset.range (k - 1), Q (i + 1) * P ^ (i + 1)) = R (k - 1) * P ^ k := by
  simpa [Nat.sub_add_cancel hk] using (hQR (k - 1))

/--
The polynomial `X + ∑ i < n, Q (i+1) * P^(i+1)` is congruent to `X` modulo `P`.
-/
private lemma dvd_lift_sum_sub_X (P : Polynomial 𝕜) (Q : ℕ → Polynomial 𝕜) (n : ℕ) :
    P ∣ (X + ∑ i ∈ Finset.range n, Q (i + 1) * P ^ (i + 1)) - X := by
  rw [add_comm X, add_sub_cancel_right]
  exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (dvd_pow_self P (Nat.succ_ne_zero i)) _

/--
In `AdjoinRoot P`, the element `root P` is a root of `P^k` for `k ≠ 0`.
-/
private lemma aeval_root_pow_eq_zero_of_ne_zero (P : Polynomial 𝕜) (k : ℕ) (hk : k ≠ 0) :
    (aeval (AdjoinRoot.root P)) (P ^ k) = (0 : AdjoinRoot P) := by
  rw [map_pow, aeval_eq, mk_self, zero_pow hk]

/-- If `P` is irreducible with nonzero derivative, reduction modulo `P` from the quotient by
`P ^ k` has a section as an algebra homomorphism for every positive `k`. -/
theorem exists_section_pow (P : Polynomial 𝕜) (hP : Irreducible P) (hP' : P.derivative ≠ 0)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ f : AdjoinRoot P →ₐ[𝕜] AdjoinRoot (P ^ k),
      (algHomOfDvd 𝕜 (P ^ k) P (dvd_pow_self P (Nat.ne_of_gt hk))).comp f =
        AlgHom.id 𝕜 (AdjoinRoot P) := by
  obtain ⟨Q, R, hQR⟩ := exists_comp_X_add_sum_mul_pow_eq_mul_pow P hP hP'
  let U := X + ∑ i ∈ Finset.range (k - 1), Q (i + 1) * P ^ (i + 1)
  have hcomp : P.comp U = R (k - 1) * P ^ k := comp_lift_sum_pred_eq_mul_pow P Q R k hk hQR
  have hroot : aeval (mk (P ^ k) U) P = 0 := by
    rw [aeval_mk_eq_mk_comp, mk_eq_zero, hcomp]
    exact dvd_mul_left _ _
  let f := liftAlgHom P (Algebra.ofId 𝕜 (AdjoinRoot (P ^ k))) (mk (P ^ k) U) hroot
  let π := algHomOfDvd 𝕜 (P ^ k) P (dvd_pow_self P (Nat.ne_of_gt hk))
  refine ⟨f, algHom_ext ?_⟩
  change π (f (root P)) = root P
  rw [show f (root P) = mk (P ^ k) U from liftAlgHom_root ..]
  rw [← aeval_eq U, ← aeval_algHom_apply, show π (root (P ^ k)) = root P from algHomOfDvd_root ..,
    aeval_eq, ← mk_X (f := P)]
  exact (mk_eq_mk (f := P)).2 (dvd_lift_sum_sub_X P Q (k - 1))

/--
Let `𝕜` be a field and let `P` be an irreducible polynomial over `𝕜`. If `P' ≠ 0`, then for every
`k ≥ 1` there exists an injective `𝕜`-algebra morphism from the field `𝕜[X]⧸(P)` into `𝕜[X]⧸(P^k)`.
-/
theorem exists_injective_algHom_pow
    (P : Polynomial 𝕜) (hP : Irreducible P) (hP' : P.derivative ≠ 0) :
    ∀ k : ℕ, 1 ≤ k → ∃ f : AdjoinRoot P →ₐ[𝕜] AdjoinRoot (P ^ k), Function.Injective f := by
  intro k hk
  obtain ⟨f, hf⟩ := exists_section_pow P hP hP' k hk
  refine ⟨f, Function.LeftInverse.injective (g := algHomOfDvd 𝕜 (P ^ k) P
    (dvd_pow_self P (Nat.ne_of_gt hk))) ?_⟩
  intro x
  exact congrArg (fun g : AdjoinRoot P →ₐ[𝕜] AdjoinRoot P => g x) hf

/--
Let `𝕜` be a field and `P` be an irreducible polynomial over `𝕜`. If `P' ≠ 0`, then for every
`k ≥ 1`, the quotient `𝕜[X]⧸(P ^ k)` contains `𝕜[X]⧸(P)` as a `𝕜`-subalgebra.
-/
theorem exists_algEquiv_subalgebra_pow
    (P : Polynomial 𝕜) (hP : Irreducible P) (hP' : P.derivative ≠ 0) :
    ∀ k : ℕ,
      1 ≤ k →
        ∃ S : Subalgebra 𝕜 (AdjoinRoot (P ^ k)), Nonempty (AdjoinRoot P ≃ₐ[𝕜] S) := by
  intro k hk
  obtain ⟨f, hf⟩ := exists_injective_algHom_pow P hP hP' k hk
  exact ⟨f.range, ⟨AlgEquiv.ofInjective f hf⟩⟩

/--
Let `𝕜` be a field and `P` be an irreducible polynomial over `𝕜`. If `P' ≠ 0`, then for every
`k ≥ 1` the local ring `𝕜[X]⧸(P ^ k)` admits the structure of an algebra over `𝕜[X]⧸(P)`.
-/
theorem nonempty_algebra_pow
    (P : Polynomial 𝕜) (hP : Irreducible P) (hP' : P.derivative ≠ 0) :
    ∀ k : ℕ, 1 ≤ k → Nonempty (Algebra (AdjoinRoot P) (AdjoinRoot (P ^ k))) := by
  intro k hk
  obtain ⟨f, _⟩ := exists_injective_algHom_pow P hP hP' k hk
  exact ⟨f.toRingHom.toAlgebra⟩

/-- In the quotient by `P ^ k`, the `k`-th power of the class of `P` vanishes. -/
lemma mk_pow_self_eq_zero (P : Polynomial 𝕜) (k : ℕ) :
    (((AdjoinRoot.mk (P ^ k)) P) ^ k : AdjoinRoot (P ^ k)) = 0 := by
  rw [← map_pow, mk_self]

/-- In `AdjoinRoot (P^k)`, the class of `P^(k-1)` is nonzero when `P` is irreducible and `k ≥ 1`. -/
lemma mk_pow_pred_ne_zero (P : Polynomial 𝕜) (hP : Irreducible P) (k : ℕ) (hk : 1 ≤ k) :
    (((AdjoinRoot.mk (P ^ k)) P) ^ (k - 1) : AdjoinRoot (P ^ k)) ≠ 0 := by
  rw [← map_pow, ne_eq, mk_eq_zero, pow_dvd_pow_iff hP.ne_zero hP.not_isUnit]
  omega

/-- Descending elimination for relations among `1, β, …, β^(k-1)` in `AdjoinRoot (P^k)`. -/
private lemma coeffs_eq_zero_of_sum_smul_mk_powers_eq_zero
    (P : Polynomial 𝕜) (hP : Irreducible P) (k : ℕ) (hk : 1 ≤ k)
    [Algebra (AdjoinRoot P) (AdjoinRoot (P ^ k))] :
    ∀ g : Fin k → AdjoinRoot P,
      (∑ i : Fin k, g i • (((AdjoinRoot.mk (P ^ k)) P) ^ (i : ℕ)) = (0 : AdjoinRoot (P ^ k))) →
        ∀ j : Fin k, g j = 0 := by
  classical
  intro g hsum j
  let β := mk (P ^ k) P
  change ∑ i : Fin k, g i • β ^ (i : ℕ) = 0 at hsum
  have hβ := mk_pow_self_eq_zero P k
  have htop := mk_pow_pred_ne_zero P hP k hk
  have hcoeff (n : ℕ) (hn : n < k) : g ⟨n, hn⟩ = 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      let j : Fin k := ⟨n, hn⟩
      let m := k - 1 - n
      have hm : n + m = k - 1 := by dsimp [m]; omega
      have hshift : ∑ i : Fin k, g i • β ^ ((i : ℕ) + m) = 0 := by
        simpa only [Finset.sum_mul, smul_mul_assoc, ← pow_add, zero_mul] using
          congrArg (fun x => x * β ^ m) hsum
      have hsingle : (∑ i : Fin k, g i • β ^ ((i : ℕ) + m)) = g j • β ^ (n + m) := by
        apply Finset.sum_eq_single j
        · intro i _ hij
          by_cases hi : (i : ℕ) < n
          · have hg : g i = 0 := ih (i : ℕ) hi i.isLt
            rw [hg, zero_smul]
          · have hne : (i : ℕ) ≠ n := fun h => hij (Fin.ext h)
            have hpow : k ≤ (i : ℕ) + m := by omega
            rw [pow_eq_zero_of_le hpow hβ, smul_zero]
        · simp
      rw [hsingle, hm] at hshift
      by_contra hne
      have hu : IsUnit (g j) :=
        (@isUnit_iff_ne_zero (AdjoinRoot P) (@instGroupWithZero 𝕜 _ P ⟨hP⟩) (g j)).2 hne
      exact htop ((IsUnit.smul_eq_zero hu).1 hshift)
  exact hcoeff (j : ℕ) j.isLt

/--
Let `𝕜` be a field and `P` be an irreducible polynomial over `𝕜`. If `P' ≠ 0`, then for every
`k ≥ 1`, the family `1, P, P^2, …, P^(k-1)` in `𝕜[X]⧸(P^k)` is linearly independent over
`𝕜[X]⧸(P)`.
-/
lemma linearIndependent_mk_powers
    (P : Polynomial 𝕜) (hP : Irreducible P) (hP' : P.derivative ≠ 0) (k : ℕ) (hk : 1 ≤ k)
    [Algebra (AdjoinRoot P) (AdjoinRoot (P ^ k))] :
    LinearIndependent (AdjoinRoot P)
      (fun i : Fin k => AdjoinRoot.mk (P ^ k) (P ^ (i : ℕ))) := by
  clear hP'
  apply Fintype.linearIndependent_iff.2
  intro g hg
  exact coeffs_eq_zero_of_sum_smul_mk_powers_eq_zero P hP k hk g
    (by simpa only [map_pow] using hg)

/-- The algebra map `ψₖ` sending the class of `X` in `AdjoinRoot (X^k)` to the class of `P`. -/
noncomputable def xPowAlgHom
    (P : Polynomial 𝕜) (k : ℕ) [Algebra (AdjoinRoot P) (AdjoinRoot (P ^ k))] :
    AdjoinRoot ((Polynomial.X : Polynomial (AdjoinRoot P)) ^ k) →ₐ[AdjoinRoot P]
      AdjoinRoot (P ^ k) := by
  refine liftAlgHom ((X : Polynomial (AdjoinRoot P)) ^ k)
    (Algebra.ofId (AdjoinRoot P) (AdjoinRoot (P ^ k))) (mk (P ^ k) P) ?_
  rw [eval₂_pow, eval₂_X]
  exact mk_pow_self_eq_zero P k

/-- The truncated polynomial map sends the distinguished root of `X ^ k` to the class of `P`
modulo `P ^ k`. -/
lemma xPowAlgHom_root
    (P : Polynomial 𝕜) (k : ℕ) [Algebra (AdjoinRoot P) (AdjoinRoot (P ^ k))] :
    xPowAlgHom (P := P) (k := k) (AdjoinRoot.root ((Polynomial.X : Polynomial (AdjoinRoot P)) ^ k)) =
      AdjoinRoot.mk (P ^ k) P := by
  exact liftAlgHom_root ..

/-- For positive `k` and irreducible `P` with nonzero derivative, the truncated polynomial map
is injective by linear independence of the powers of the class of `P` over the supplied algebra. -/
lemma xPowAlgHom_injective
    (P : Polynomial 𝕜) (hP : Irreducible P) (hP' : P.derivative ≠ 0) (k : ℕ) (hk : 1 ≤ k)
    [Algebra (AdjoinRoot P) (AdjoinRoot (P ^ k))] :
    Function.Injective (xPowAlgHom (P := P) (k := k)) := by
  let pb := powerBasis' ((monic_X (R := AdjoinRoot P)).pow k)
  have hnt : Nontrivial (AdjoinRoot P) :=
    AdjoinRoot.nontrivial P (ne_of_gt (degree_pos_of_irreducible hP))
  have hdim : pb.dim = k := @natDegree_X_pow (AdjoinRoot P) _ hnt k
  let φ := (xPowAlgHom P k).toLinearMap
  apply LinearMap.injective_of_linearIndependent (f := φ) pb.basis.span_eq
  have hli := linearIndependent_mk_powers P hP hP' k hk
  have htransport := hli.comp (finCongr hdim) (finCongr hdim).injective
  have hvalues : φ ∘ pb.basis =
      (fun i : Fin k => mk (P ^ k) (P ^ (i : ℕ))) ∘ finCongr hdim := by
    funext i
    simp only [Function.comp_apply, PowerBasis.coe_basis, pb, powerBasis'_gen, φ,
      AlgHom.toLinearMap_apply, map_pow, xPowAlgHom_root, finCongr_apply_coe]
  rw [hvalues]
  exact htransport

/-- The `AdjoinRoot P`-dimension of `AdjoinRoot (X^k)` is `k`. -/
lemma finrank_xPow (P : Polynomial 𝕜) (hP : Irreducible P) (k : ℕ) :
    Module.finrank (AdjoinRoot P) (AdjoinRoot ((Polynomial.X : Polynomial (AdjoinRoot P)) ^ k)) =
      k := by
  have hnt : Nontrivial (AdjoinRoot P) :=
    AdjoinRoot.nontrivial P (ne_of_gt (degree_pos_of_irreducible hP))
  have hrank := @commRing_strongRankCondition (AdjoinRoot P) _ hnt
  exact (@finrank_quotient_span_eq_natDegree' (AdjoinRoot P) _ _ hrank (monic_X.pow k)).trans
    (@natDegree_X_pow (AdjoinRoot P) _ hnt k)

/-- The `AdjoinRoot P`-dimension of `AdjoinRoot (P^k)` is `k` under the scalar tower hypothesis. -/
lemma finrank_pow
    (P : Polynomial 𝕜) (hP : Irreducible P) (k : ℕ)
    [Algebra (AdjoinRoot P) (AdjoinRoot (P ^ k))]
    [IsScalarTower 𝕜 (AdjoinRoot P) (AdjoinRoot (P ^ k))] :
    Module.finrank (AdjoinRoot P) (AdjoinRoot (P ^ k)) = k := by
  classical
  -- Local instance justification (proof-local temporary data): Mathlib's field instance on the residue field uses the given irreducibility proof.
  haveI : Fact (Irreducible P) := ⟨hP⟩
  have hdegPpos : 0 < P.natDegree :=
    natDegree_pos_iff_degree_pos.2 (degree_pos_of_irreducible hP)
  have finrank_base : Module.finrank 𝕜 (AdjoinRoot P) = P.natDegree :=
    finrank_quotient_span_eq_natDegree
  have finrank_target : Module.finrank 𝕜 (AdjoinRoot (P ^ k)) = (P ^ k).natDegree :=
    finrank_quotient_span_eq_natDegree
  -- Apply the tower finrank formula and cancel `P.natDegree`.
  have hmul :
      Module.finrank 𝕜 (AdjoinRoot P) *
          Module.finrank (AdjoinRoot P) (AdjoinRoot (P ^ k)) =
        Module.finrank 𝕜 (AdjoinRoot (P ^ k)) := by
    simpa [Nat.mul_comm] using
      (Module.finrank_mul_finrank 𝕜 (AdjoinRoot P) (AdjoinRoot (P ^ k)))
  -- Rewrite the finranks in terms of `natDegree`.
  have hmul' :
      P.natDegree * Module.finrank (AdjoinRoot P) (AdjoinRoot (P ^ k)) =
        (P ^ k).natDegree := by
    simpa [finrank_base, finrank_target, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hmul
  -- `natDegree (P^k) = k * natDegree P`.
  have hdegpow : (P ^ k).natDegree = k * P.natDegree := by
    simp [Polynomial.natDegree_pow]
  -- Cancel `P.natDegree`.
  have :
      P.natDegree * Module.finrank (AdjoinRoot P) (AdjoinRoot (P ^ k)) =
        P.natDegree * k := by
    simpa [hdegpow, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hmul'
  exact mul_left_cancel₀ (Nat.ne_of_gt hdegPpos) this

/--
Let `𝕜` be a field and `P` be an irreducible polynomial over `𝕜`. If `P' ≠ 0`, then `𝕜[X]⧸(P ^ k)`
for `1 ≤ k` is isomorphic to `(𝕜[X]⧸(P))[Y]⧸(Y ^ k)` over `𝕜[X]⧸(P)` under the supplied
algebra and scalar tower. The isomorphism from the truncation sends `Y` to the class of `P`.
-/
theorem exists_xPowAlgEquiv
    (P : Polynomial 𝕜) (hP : Irreducible P) (hP' : P.derivative ≠ 0) (k : ℕ) (hk : 1 ≤ k)
    [Algebra (AdjoinRoot P) (AdjoinRoot (P ^ k))]
    [IsScalarTower 𝕜 (AdjoinRoot P) (AdjoinRoot (P ^ k))] :
    ∃ e :
        AdjoinRoot ((Polynomial.X : Polynomial (AdjoinRoot P)) ^ k) ≃ₐ[AdjoinRoot P]
          AdjoinRoot (P ^ k),
      e (AdjoinRoot.root ((Polynomial.X : Polynomial (AdjoinRoot P)) ^ k)) =
        AdjoinRoot.mk (P ^ k) P := by
  classical
  -- Local instance justification (proof-local temporary data): Mathlib's field instance on the residue field uses the given irreducibility proof.
  haveI : Fact (Irreducible P) := ⟨hP⟩
  let ψ : AdjoinRoot ((Polynomial.X : Polynomial (AdjoinRoot P)) ^ k) →ₐ[AdjoinRoot P]
      AdjoinRoot (P ^ k) :=
    AdjoinRoot.xPowAlgHom (P := P) (k := k)
  have hψroot :
      ψ (AdjoinRoot.root ((Polynomial.X : Polynomial (AdjoinRoot P)) ^ k)) =
        AdjoinRoot.mk (P ^ k) P := by
    simpa [ψ] using (AdjoinRoot.xPowAlgHom_root (P := P) (k := k))
  have hψ_inj : Function.Injective ψ := by
    simpa [ψ] using
      (AdjoinRoot.xPowAlgHom_injective (P := P) (hP := hP) (hP' := hP') (k := k) (hk := hk))
  -- Compare finranks over `AdjoinRoot P` to deduce surjectivity.
  have finrank_dom :
      Module.finrank (AdjoinRoot P)
          (AdjoinRoot ((Polynomial.X : Polynomial (AdjoinRoot P)) ^ k)) =
        k := by
    simpa using (AdjoinRoot.finrank_xPow (P := P) (hP := hP) (k := k))
  have finrank_cod :
      Module.finrank (AdjoinRoot P) (AdjoinRoot (P ^ k)) = k := by
    simpa using (finrank_pow (P := P) (hP := hP) (k := k))
  have hfin :
      Module.finrank (AdjoinRoot P)
          (AdjoinRoot ((Polynomial.X : Polynomial (AdjoinRoot P)) ^ k)) =
        Module.finrank (AdjoinRoot P) (AdjoinRoot (P ^ k)) := by
    simp [finrank_dom, finrank_cod]
  have hψ_surj : Function.Surjective ψ := by
    -- Use the finite-dimensional linear algebra lemma over the field `AdjoinRoot P`.
    -- Local instance justification (proof-local temporary data): The power basis of the target gives finiteness over 𝕜.
    haveI : Module.Finite 𝕜 (AdjoinRoot (P ^ k)) :=
      Module.Finite.of_basis (powerBasis (pow_ne_zero k hP.ne_zero)).basis
    -- Local instance justification (proof-local temporary data): The supplied tower transfers target finiteness to AdjoinRoot P.
    haveI : Module.Finite (AdjoinRoot P) (AdjoinRoot (P ^ k)) :=
      Module.Finite.right 𝕜 (AdjoinRoot P) (AdjoinRoot (P ^ k))
    -- Local instance justification (proof-local temporary data): The monic polynomial X ^ k gives a finite power basis.
    haveI : Module.Finite (AdjoinRoot P)
        (AdjoinRoot ((X : Polynomial (AdjoinRoot P)) ^ k)) :=
      (monic_X.pow k).finite_adjoinRoot
    have hsurj_lin :
        Function.Surjective (ψ.toLinearMap : _ →ₗ[AdjoinRoot P] _) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1
        (by
          -- `ψ.toLinearMap` has the same underlying function as `ψ`.
          simpa using hψ_inj)
    simpa using hsurj_lin
  have hψ_bij : Function.Bijective ψ := ⟨hψ_inj, hψ_surj⟩
  refine ⟨AlgEquiv.ofBijective ψ hψ_bij, ?_⟩
  exact (AlgEquiv.ofBijective_apply ψ hψ_bij _).trans hψroot

private theorem exists_xPowAlgEquiv_restrictScalars
    (P : Polynomial 𝕜) (hP : Irreducible P) (hP' : P.derivative ≠ 0)
    (k : ℕ) (hk : 1 ≤ k) :
    Nonempty (AdjoinRoot ((X : Polynomial (AdjoinRoot P)) ^ k) ≃ₐ[𝕜] AdjoinRoot (P ^ k)) := by
  obtain ⟨S, ⟨eS⟩⟩ := exists_algEquiv_subalgebra_pow P hP hP' k hk
  let f : AdjoinRoot P →ₐ[𝕜] AdjoinRoot (P ^ k) := S.val.comp eS.toAlgHom
  -- Local instance justification (noncanonical choice): The chosen coefficient embedding defines the algebra structure on the power quotient in this proof.
  letI : Algebra (AdjoinRoot P) (AdjoinRoot (P ^ k)) := f.toRingHom.toAlgebra
  -- Local instance justification (proof-local temporary data): The chosen embedding commutes with base scalars, so the algebra structure just constructed forms a scalar tower.
  haveI : IsScalarTower 𝕜 (AdjoinRoot P) (AdjoinRoot (P ^ k)) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      simpa [RingHom.algebraMap_toAlgebra] using (f.commutes x).symm
  obtain ⟨e, -⟩ := exists_xPowAlgEquiv P hP hP' k hk
  exact ⟨e.restrictScalars 𝕜⟩

/--
Let `𝕜` be a field. Let `P₁` and `P₂` be irreducible polynomials over `𝕜` and let `k` be a
positive integer. If `P₁` and `P₂` are separable (i.e. `Pᵢ' ≠ 0`), then the local rings
`𝕜[X]⧸(P₁ ^ k)` and `𝕜[X]⧸(P₂ ^ k)` are isomorphic if and only if their residue fields `𝕜[X]⧸(P₁)`
and `𝕜[X]⧸(P₂)` are isomorphic.
-/
theorem nonempty_ringEquiv_pow_iff
    (P₁ P₂ : Polynomial 𝕜) (hP₁ : Irreducible P₁) (hP₂ : Irreducible P₂)
    (hP₁' : P₁.derivative ≠ 0) (hP₂' : P₂.derivative ≠ 0) (k : ℕ) (hk : 1 ≤ k) :
    Nonempty (AdjoinRoot (P₁ ^ k) ≃+* AdjoinRoot (P₂ ^ k)) ↔
      Nonempty (AdjoinRoot P₁ ≃+* AdjoinRoot P₂) := by
  obtain ⟨e₁⟩ := exists_xPowAlgEquiv_restrictScalars P₁ hP₁ hP₁' k hk
  obtain ⟨e₂⟩ := exists_xPowAlgEquiv_restrictScalars P₂ hP₂ hP₂' k hk
  -- Local instance justification (proof-local temporary data): The given irreducibility proofs provide the field structures on the two coefficient quotients for truncation classification.
  haveI : Fact (Irreducible P₁) := ⟨hP₁⟩
  -- Local instance justification (proof-local temporary data): The second coefficient quotient is a field by its own given irreducibility proof.
  haveI : Fact (Irreducible P₂) := ⟨hP₂⟩
  have h := nonempty_ringEquiv_xPow_iff (AdjoinRoot P₁) (AdjoinRoot P₂) k hk
  constructor
  · rintro ⟨e⟩
    exact h.1 ⟨e₁.toRingEquiv.trans (e.trans e₂.toRingEquiv.symm)⟩
  · intro he
    obtain ⟨e⟩ := h.2 he
    exact ⟨e₁.toRingEquiv.symm.trans (e.trans e₂.toRingEquiv)⟩

/--
Let `P₁` and `P₂` be two irreducible polynomials over `𝕜` and `k` a positive integer. If `P₁` and
`P₂` are separable (i.e. `Pᵢ' ≠ 0`), then the local rings `𝕜[X]⧸(P₁ ^ k)` and `𝕜[X]⧸(P₂ ^ k)` are
isomorphic as `𝕜`-algebras if and only if their residue fields `𝕜[X]⧸(P₁)` and `𝕜[X]⧸(P₂)` are
isomorphic as `𝕜`-algebras.
-/
theorem nonempty_algEquiv_pow_iff
    (P₁ P₂ : Polynomial 𝕜) (hP₁ : Irreducible P₁) (hP₂ : Irreducible P₂)
    (hP₁' : P₁.derivative ≠ 0) (hP₂' : P₂.derivative ≠ 0) (k : ℕ) (hk : 1 ≤ k) :
    Nonempty (AdjoinRoot (P₁ ^ k) ≃ₐ[𝕜] AdjoinRoot (P₂ ^ k)) ↔
      Nonempty (AdjoinRoot P₁ ≃ₐ[𝕜] AdjoinRoot P₂) := by
  obtain ⟨e₁⟩ := exists_xPowAlgEquiv_restrictScalars P₁ hP₁ hP₁' k hk
  obtain ⟨e₂⟩ := exists_xPowAlgEquiv_restrictScalars P₂ hP₂ hP₂' k hk
  -- Local instance justification (proof-local temporary data): The given irreducibility proofs provide the field structures on the two coefficient quotients for truncation classification.
  haveI : Fact (Irreducible P₁) := ⟨hP₁⟩
  -- Local instance justification (proof-local temporary data): The second coefficient quotient is a field by its own given irreducibility proof.
  haveI : Fact (Irreducible P₂) := ⟨hP₂⟩
  have h := nonempty_algEquiv_xPow_iff (𝕜 := 𝕜) (AdjoinRoot P₁) (AdjoinRoot P₂) k hk
  constructor
  · rintro ⟨e⟩
    exact h.1 ⟨e₁.trans (e.trans e₂.symm)⟩
  · intro he
    obtain ⟨e⟩ := h.2 he
    exact ⟨e₁.symm.trans (e.trans e₂)⟩

end AdjoinRoot
