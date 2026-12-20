/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/

module

public import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Smith bases for submodules over a principal ideal domain

Nested submodules of a finite free module over a PID admit diagonal bases with
ordered invariant factors.
-/

@[expose] public section

universe u v w

namespace MatDecompFormal.Instances

/-- A submodule of a finite free module over a PID admits Smith normal form bases. -/
theorem exists_pid_submodule_smith_normal_form
    (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (M : Type v) [AddCommGroup M] [Module R M]
    (ι : Type w) [Finite ι]
    (b : Module.Basis ι R M) (N : Submodule R M) :
    ∃ n : ℕ, Nonempty (Module.Basis.SmithNormalForm N ι n) := by
  let snf := N.smithNormalForm b
  exact ⟨snf.1, ⟨snf.2⟩⟩

/-- A total divisibility chain along the natural order of `Fin n`. -/
def FinDividesChain {R : Type u} [Dvd R] {n : ℕ} (a : Fin n → R) : Prop :=
  ∀ i j : Fin n, (i : Nat) ≤ (j : Nat) → a i ∣ a j

/-- Smith normal form basis data for a submodule `N`, with each coefficient
dividing every coefficient at a later index. -/
structure SmithNormalFormWithChain
    {R : Type u} [CommRing R]
    {M : Type v} [AddCommGroup M] [Module R M]
    (N : Submodule R M) (ι : Type w) (n : ℕ) where
  snf : Module.Basis.SmithNormalForm N ι n
  chain : FinDividesChain snf.a

namespace SmithNormalFormWithChain

/-- Combine Smith normal form basis data with a divisibility chain on its coefficients. -/
def ofBasis
    {R : Type u} [CommRing R]
    {M : Type v} [AddCommGroup M] [Module R M]
    {N : Submodule R M} {ι : Type w} {n : ℕ}
    (snf : Module.Basis.SmithNormalForm N ι n) (chain : FinDividesChain snf.a) :
    SmithNormalFormWithChain N ι n :=
  ⟨snf, chain⟩

end SmithNormalFormWithChain

/-- In an ordered divisibility chain, each coefficient divides its successor. -/
lemma finDividesChain_adjacent {R : Type u} [Dvd R] {n : ℕ} {a : Fin n → R}
    (h : FinDividesChain a) :
    ∀ k : Fin n, (hnext : (k : Nat) + 1 < n) →
      a k ∣ a ⟨(k : Nat) + 1, hnext⟩ := by
  intro k hnext
  exact h k ⟨(k : Nat) + 1, hnext⟩ (Nat.le_succ _)

/-- Prepending a common divisor of all tail coefficients preserves an ordered divisibility chain. -/
lemma finDividesChain_cons {R : Type u} [Monoid R] {n : ℕ}
    {a0 : R} {a : Fin n → R}
    (hhead : ∀ i : Fin n, a0 ∣ a i)
    (htail : FinDividesChain a) :
    FinDividesChain (Fin.cons a0 a) := by
  intro i j hij
  cases i using Fin.cases with
  | zero =>
      cases j using Fin.cases with
      | zero =>
          exact dvd_refl a0
      | succ j =>
          simpa using hhead j
  | succ i =>
      cases j using Fin.cases with
      | zero =>
          exact False.elim ((Nat.not_succ_le_zero (i : Nat)) hij)
      | succ j =>
          have hij' : (i : Nat) ≤ (j : Nat) := Nat.succ_le_succ_iff.mp hij
          simpa using htail i j hij'

section PIDChain

open Submodule.IsPrincipal Set Submodule

variable {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

omit [IsDomain R] in
/--
The generator of a maximal principal projection image divides the value of
any coordinate functional on a vector in the projection kernel, provided the
functional vanishes on a preimage of the generator in the submodule.
-/
private theorem generator_maximal_submoduleImage_dvd_of_tail
    {N O : Submodule R M} (hNO : N ≤ O) {ϕ : O →ₗ[R] R}
    (hϕ : ∀ ψ : O →ₗ[R] R, ¬ϕ.submoduleImage N < ψ.submoduleImage N)
    [(ϕ.submoduleImage N).IsPrincipal]
    {y : M} (yN : y ∈ N)
    (ϕy_eq : ϕ ⟨y, hNO yN⟩ = generator (ϕ.submoduleImage N))
    {z : M} (zN : z ∈ N)
    (hzϕ : ϕ ⟨z, hNO zN⟩ = 0)
    (ψ : O →ₗ[R] R) :
    ψ ⟨y, hNO yN⟩ = 0 →
    generator (ϕ.submoduleImage N) ∣ ψ ⟨z, hNO zN⟩ := by
  intro hψy
  let a : R := generator (ϕ.submoduleImage N)
  let x : R := ψ ⟨z, hNO zN⟩
  let d : R := generator (Submodule.span R {a, x})
  have d_dvd_left : d ∣ a :=
    (mem_iff_generator_dvd _).mp (subset_span (mem_insert _ _))
  have d_dvd_right : d ∣ x :=
    (mem_iff_generator_dvd _).mp (subset_span (mem_insert_of_mem _ (mem_singleton _)))
  have hspan_a_le_d : Ideal.span ({a} : Set R) ≤ Ideal.span ({d} : Set R) :=
    Ideal.span_singleton_le_span_singleton.mpr d_dvd_left
  obtain ⟨r₁, r₂, d_eq⟩ : ∃ r₁ r₂ : R, d = r₁ * a + r₂ * x := by
    obtain ⟨r₁, r₂', hr₂', hr₁⟩ :=
      mem_span_insert.mp
        (IsPrincipal.generator_mem (Submodule.span R {a, x}))
    obtain ⟨r₂, rfl⟩ := mem_span_singleton.mp hr₂'
    exact ⟨r₁, r₂, hr₁⟩
  let ψ' : O →ₗ[R] R := r₁ • ϕ + r₂ • ψ
  have hspan_d_le_psi : Ideal.span ({d} : Set R) ≤ ψ'.submoduleImage N := by
    rw [Ideal.span_le, singleton_subset_iff, SetLike.mem_coe,
      LinearMap.mem_submoduleImage_of_le hNO]
    let yzN : y + z ∈ N := N.add_mem yN zN
    have hyz_eq :
        (⟨y + z, hNO yzN⟩ : O) = ⟨y, hNO yN⟩ + ⟨z, hNO zN⟩ := by
      ext
      rfl
    have hphi_yz : ϕ ⟨y + z, hNO yzN⟩ = a := by
      calc
        ϕ ⟨y + z, hNO yzN⟩ =
            ϕ (⟨y, hNO yN⟩ + ⟨z, hNO zN⟩) :=
              congrArg (fun t : O => ϕ t) hyz_eq
        _ = a := by
          rw [map_add, ϕy_eq, hzϕ, add_zero]
    have hpsi_yz : ψ ⟨y + z, hNO yzN⟩ = x := by
      calc
        ψ ⟨y + z, hNO yzN⟩ =
            ψ (⟨y, hNO yN⟩ + ⟨z, hNO zN⟩) :=
              congrArg (fun t : O => ψ t) hyz_eq
        _ = x := by
          rw [map_add, hψy, zero_add]
    refine ⟨y + z, yzN, ?_⟩
    change r₁ * ϕ ⟨y + z, hNO yzN⟩ +
        r₂ * ψ ⟨y + z, hNO yzN⟩ = d
    rw [d_eq]
    simp [hphi_yz, hpsi_yz]
  have hphi_le_psi : ϕ.submoduleImage N ≤ ψ'.submoduleImage N := by
    rw [← span_singleton_generator (ϕ.submoduleImage N)]
    exact hspan_a_le_d.trans hspan_d_le_psi
  have hpsi_le_phi : ψ'.submoduleImage N ≤ ϕ.submoduleImage N :=
    (not_lt_iff_le_imp_ge.mp (hϕ ψ')) hphi_le_psi
  have hd_mem : d ∈ ϕ.submoduleImage N :=
    hpsi_le_phi (hspan_d_le_psi (Submodule.mem_span_singleton_self d))
  exact dvd_trans ((mem_iff_generator_dvd _).mp hd_mem) d_dvd_right

end PIDChain

section StrengthenedPIDSubmodule

open Submodule.IsPrincipal Set Submodule Module

variable {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

/--
For nested submodules over a PID, split off a first basis vector and its
diagonal coefficient. Any diagonal bases of the remaining submodules extend
with this coefficient at the head, and it divides every tail coefficient.
-/
private theorem submodule_basis_of_pid_aux_with_chain {ι : Type*} [Finite ι]
    {O : Type*} [AddCommGroup O] [Module R O]
    (M N : Submodule R O) (b'M : Basis ι R M)
    (N_bot : N ≠ ⊥) (N_le_M : N ≤ M) :
    ∃ y ∈ M, ∃ a : R, a • y ∈ N ∧ ∃ M' ≤ M, ∃ N' ≤ N,
      N' ≤ M' ∧ (∀ (c : R) (z : O), z ∈ M' → c • y + z = 0 → c = 0) ∧
      (∀ (c : R) (z : O), z ∈ N' → c • a • y + z = 0 → c = 0) ∧
      ∀ (n') (bN' : Basis (Fin n') R N'),
        ∃ bN : Basis (Fin (n' + 1)) R N,
          ∀ (m') (hn'm' : n' ≤ m') (bM' : Basis (Fin m') R M'),
            ∃ (hnm : n' + 1 ≤ m' + 1) (bM : Basis (Fin (m' + 1)) R M),
              ∀ as : Fin n' → R,
                (∀ i : Fin n',
                  (bN' i : O) = as i • (bM' (Fin.castLE hn'm' i) : O)) →
                  ∃ as' : Fin (n' + 1) → R,
                    (∀ i : Fin (n' + 1),
                      (bN i : O) = as' i • (bM (Fin.castLE hnm i) : O)) ∧
                    as' = Fin.cons a as ∧
                    ∀ i : Fin n', a ∣ as i := by
  have : ∃ ϕ : M →ₗ[R] R,
      ∀ ψ : M →ₗ[R] R, ¬ϕ.submoduleImage N < ψ.submoduleImage N := by
    obtain ⟨P, P_eq, P_max⟩ :=
      set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian R R) _
        (show (Set.range fun ψ : M →ₗ[R] R ↦ ψ.submoduleImage N).Nonempty from
          ⟨_, Set.mem_range.mpr ⟨0, rfl⟩⟩)
    obtain ⟨ϕ, rfl⟩ := Set.mem_range.mp P_eq
    exact ⟨ϕ, fun ψ hψ ↦ P_max _ ⟨_, rfl⟩ hψ⟩
  let ϕ := this.choose
  have ϕ_max := this.choose_spec
  let a := generator (ϕ.submoduleImage N)
  have a_mem : a ∈ ϕ.submoduleImage N := generator_mem _
  by_cases a_zero : a = 0
  · have := eq_bot_of_generator_maximal_submoduleImage_eq_zero b'M N_le_M ϕ_max a_zero
    contradiction
  obtain ⟨y, yN, ϕy_eq⟩ := (LinearMap.mem_submoduleImage_of_le N_le_M).mp a_mem
  have hdvd : ∀ i, a ∣ b'M.coord i ⟨y, N_le_M yN⟩ := fun i ↦
    generator_maximal_submoduleImage_dvd N_le_M ϕ_max y yN ϕy_eq (b'M.coord i)
  choose c hc using hdvd
  cases nonempty_fintype ι
  let y' : O := ∑ i, c i • b'M i
  have y'M : y' ∈ M := M.sum_mem fun i _ ↦ M.smul_mem (c i) (b'M i).2
  have mk_y' : (⟨y', y'M⟩ : M) = ∑ i, c i • b'M i :=
    Subtype.ext
      (show y' = M.subtype _ by
        simp only [map_sum, map_smul]
        rfl)
  have a_smul_y' : a • y' = y := by
    refine Subtype.mk_eq_mk.mp (show (a • ⟨y', y'M⟩ : M) = ⟨y, N_le_M yN⟩ from ?_)
    rw [← b'M.sum_repr ⟨y, N_le_M yN⟩, mk_y', Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_smul, ← hc]
    rfl
  refine ⟨y', y'M, a, a_smul_y'.symm ▸ yN, ?_⟩
  have ϕy'_eq : ϕ ⟨y', y'M⟩ = 1 :=
    mul_left_cancel₀ a_zero
      (calc
        a • ϕ ⟨y', y'M⟩ = ϕ ⟨a • y', _⟩ := (ϕ.map_smul a ⟨y', y'M⟩).symm
        _ = ϕ ⟨y, N_le_M yN⟩ := by simp only [a_smul_y']
        _ = a := ϕy_eq
        _ = a * 1 := (mul_one a).symm)
  have ϕy'_ne_zero : ϕ ⟨y', y'M⟩ ≠ 0 := by simpa only [ϕy'_eq] using one_ne_zero
  let M' : Submodule R O := (LinearMap.ker ϕ).map M.subtype
  let N' : Submodule R O := (LinearMap.ker (ϕ.comp (inclusion N_le_M))).map N.subtype
  have M'_le_M : M' ≤ M := M.map_subtype_le (LinearMap.ker ϕ)
  have N'_le_M' : N' ≤ M' := by
    intro x hx
    simp only [N', mem_map, LinearMap.mem_ker] at hx ⊢
    obtain ⟨⟨x, xN⟩, hx, rfl⟩ := hx
    exact ⟨⟨x, N_le_M xN⟩, hx, rfl⟩
  have N'_le_N : N' ≤ N := N.map_subtype_le (LinearMap.ker (ϕ.comp (inclusion N_le_M)))
  refine ⟨M', M'_le_M, N', N'_le_N, N'_le_M', ?_⟩
  have y'_ortho_M' : ∀ (c : R), ∀ z ∈ M', c • y' + z = 0 → c = 0 := by
    intro c x xM' hc
    obtain ⟨⟨x, xM⟩, hx', rfl⟩ := Submodule.mem_map.mp xM'
    rw [LinearMap.mem_ker] at hx'
    have hc' : (c • ⟨y', y'M⟩ + ⟨x, xM⟩ : M) = 0 := by
      exact @Subtype.coe_injective O (· ∈ M) _ _ hc
    simpa only [LinearMap.map_add, LinearMap.map_zero, LinearMap.map_smul, smul_eq_mul, add_zero,
      mul_eq_zero, ϕy'_ne_zero, hx', or_false] using congr_arg ϕ hc'
  have ay'_ortho_N' : ∀ (c : R), ∀ z ∈ N', c • a • y' + z = 0 → c = 0 := by
    intro c z zN' hc
    refine (mul_eq_zero.mp (y'_ortho_M' (a * c) z (N'_le_M' zN') ?_)).resolve_left a_zero
    rw [mul_comm, mul_smul, hc]
  refine ⟨y'_ortho_M', ay'_ortho_N', fun n' bN' ↦ ⟨?_, ?_⟩⟩
  · refine Basis.mkFinConsOfLE y yN bN' N'_le_N ?_ ?_
    · intro c z zN' hc
      refine ay'_ortho_N' c z zN' ?_
      rwa [← a_smul_y'] at hc
    · intro z zN
      obtain ⟨b, hb⟩ : _ ∣ ϕ ⟨z, N_le_M zN⟩ :=
        generator_submoduleImage_dvd_of_mem N_le_M ϕ zN
      refine ⟨-b, Submodule.mem_map.mpr ⟨⟨_, N.sub_mem zN (N.smul_mem b yN)⟩, ?_, ?_⟩⟩
      · refine LinearMap.mem_ker.mpr
          (show ϕ (⟨z, N_le_M zN⟩ - b • ⟨y, N_le_M yN⟩) = 0 from ?_)
        rw [LinearMap.map_sub, LinearMap.map_smul, hb, ϕy_eq, smul_eq_mul, mul_comm, sub_self]
      · simp only [sub_eq_add_neg, neg_smul, coe_subtype]
  intro m' hn'm' bM'
  let hnm : n' + 1 ≤ m' + 1 := Nat.succ_le_succ hn'm'
  let bM : Basis (Fin (m' + 1)) R M := by
    refine Basis.mkFinConsOfLE y' y'M bM' M'_le_M y'_ortho_M' ?_
    intro z zM
    refine ⟨-ϕ ⟨z, zM⟩, ⟨⟨z, zM⟩ - ϕ ⟨z, zM⟩ • ⟨y', y'M⟩, LinearMap.mem_ker.mpr ?_, ?_⟩⟩
    · rw [LinearMap.map_sub, LinearMap.map_smul, ϕy'_eq, smul_eq_mul, mul_one, sub_self]
    · rw [LinearMap.map_sub, LinearMap.map_smul, sub_eq_add_neg, neg_smul]
      rfl
  refine ⟨hnm, bM, ?_⟩
  intro as h
  refine ⟨Fin.cons a as, ?_, rfl, ?_⟩
  · intro i
    rw [Basis.coe_mkFinConsOfLE, Basis.coe_mkFinConsOfLE]
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · simp only [Fin.cons_zero, Fin.castLE_zero]
      exact a_smul_y'.symm
    · rw [Fin.castLE_succ]
      simpa [Submodule.coe_inclusion] using h i
  · intro i
    let tailIdx : Fin (m' + 1) := (Fin.castLE hn'm' i).succ
    let ψ : M →ₗ[R] R := bM.coord tailIdx
    have hψ_y : ψ ⟨y, N_le_M yN⟩ = 0 := by
      have hy_eq : (⟨y, N_le_M yN⟩ : M) = a • ⟨y', y'M⟩ := by
        ext
        exact a_smul_y'.symm
      have hy'_basis : (⟨y', y'M⟩ : M) = bM 0 := by
        ext
        rw [Basis.coe_mkFinConsOfLE]
        simp
      rw [hy_eq, hy'_basis]
      simp [ψ, tailIdx]
    have zN' : ((bN' i : N') : O) ∈ N' := (bN' i).2
    have zN : ((bN' i : N') : O) ∈ N := N'_le_N zN'
    have hzϕ : ϕ ⟨(bN' i : O), N_le_M zN⟩ = 0 := by
      change (ϕ.comp (inclusion N_le_M)) ⟨(bN' i : O), zN⟩ = 0
      obtain ⟨x, hxker, hxeq⟩ := Submodule.mem_map.mp zN'
      rw [LinearMap.mem_ker] at hxker
      have hxsub : (⟨(bN' i : O), zN⟩ : N) = x := by
        ext
        exact hxeq.symm
      simpa [hxsub] using hxker
    have hψ_z : ψ ⟨(bN' i : O), N_le_M zN⟩ = as i := by
      have hz_eq : (⟨(bN' i : O), N_le_M zN⟩ : M) = as i • bM tailIdx := by
        ext
        rw [h i]
        congr 1
        rw [Basis.coe_mkFinConsOfLE]
        simp [tailIdx]
      rw [hz_eq]
      simp [ψ, tailIdx]
    have hdiv :=
      generator_maximal_submoduleImage_dvd_of_tail
        (R := R) (M := O) (N := N) (O := M)
        N_le_M ϕ_max yN ϕy_eq zN hzϕ ψ hψ_y
    simpa [hψ_z] using hdiv

/--
For nested submodules of a finite free module over a PID, there are finite
bases in which the inclusion is diagonal, with each coefficient dividing every
later coefficient.
-/
theorem Submodule.exists_smith_normal_form_of_le_with_chain
    {M : Type v} [AddCommGroup M] [Module R M]
    {ι : Type*} [Finite ι] (b : Module.Basis ι R M)
    (N O : Submodule R M) (N_le_O : N ≤ O) :
    ∃ (n o : ℕ) (hno : n ≤ o)
      (bO : Module.Basis (Fin o) R O)
      (bN : Module.Basis (Fin n) R N)
      (a : Fin n → R),
      (∀ i, (bN i : M) = a i • bO (Fin.castLE hno i)) ∧
      FinDividesChain a := by
  cases nonempty_fintype ι
  induction O using Submodule.inductionOnRank b generalizing N with
  | ih M0 ih =>
      obtain ⟨m, b'M⟩ := M0.basisOfPid b
      by_cases N_bot : N = ⊥
      · subst N_bot
        refine ⟨0, m, Nat.zero_le _, b'M, Module.Basis.empty _, finZeroElim,
          ?_, ?_⟩
        · intro i
          exact False.elim (Nat.not_lt_zero _ i.2)
        · intro i
          exact False.elim (Nat.not_lt_zero _ i.2)
      obtain ⟨y, hy, a, _, M', M'_le_M, N', _, N'_le_M', y_ortho, _, h⟩ :=
        submodule_basis_of_pid_aux_with_chain M0 N b'M N_bot N_le_O
      obtain ⟨n', m', hn'm', bM', bN', as', has', hchain'⟩ :=
        ih M' M'_le_M y hy y_ortho N' N'_le_M'
      obtain ⟨bN, h'⟩ := h n' bN'
      obtain ⟨hmn, bM, h''⟩ := h' m' hn'm' bM'
      obtain ⟨as, has, has_eq, hhead⟩ := h'' as' has'
      refine ⟨_, _, hmn, bM, bN, as, has, ?_⟩
      rw [has_eq]
      exact finDividesChain_cons hhead hchain'

/-- A submodule of a finite free module over a PID admits Smith bases with ordered invariant factors. -/
theorem Submodule.exists_smithNormalFormWithChain
    {M : Type v} [AddCommGroup M] [Module R M]
    {ι : Type*} [Finite ι] (b : Module.Basis ι R M) (N : Submodule R M) :
    ∃ n : ℕ, Nonempty (SmithNormalFormWithChain N ι n) := by
  classical
  rcases
    Submodule.exists_smith_normal_form_of_le_with_chain (R := R) b N ⊤ le_top
    with ⟨n, o, hno, bO, bN, a, hsnf, hchain⟩
  let bO' := bO.map (LinearEquiv.ofTop _ rfl)
  let e := bO'.indexEquiv b
  refine ⟨n, ⟨?_⟩⟩
  refine SmithNormalFormWithChain.ofBasis
    { bM := bO'.reindex e
      bN := bN
      f := (Fin.castLEEmb hno).trans e.toEmbedding
      a := a
      snf := ?_ } hchain
  intro i
  simp only [bO', hsnf, Module.Basis.map_apply, LinearEquiv.ofTop_apply,
    Module.Basis.reindex_apply, Equiv.toEmbedding_apply, Function.Embedding.trans_apply,
    Fin.castLEEmb_apply, Equiv.symm_apply_apply]

end StrengthenedPIDSubmodule

end MatDecompFormal.Instances
