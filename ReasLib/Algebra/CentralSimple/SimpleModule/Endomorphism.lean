/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/RingTheory/Morita/End.lean
-/

module

public import ReasLib.Algebra.CentralSimple.SimpleModule.DirectSum
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.Module
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.SimpleRing.Congr
public import Mathlib.RingTheory.SimpleRing.Matrix
public import ReasLib.RingTheory.Morita.End

@[expose] public section

/-! # Endomorphism rings of simple modules

This file establishes properties of endomorphism rings of simple modules over simple
Artinian algebras: invertibility of nonzero endomorphisms (Schur's lemma),
finite-dimensionality, center equivalence, the dimension formula, and the matrix
description for finite modules.
-/

universe u v w w' w''

section SimpleModuleEndomorphisms

open Module.End

variable {k : Type u} {A : Type v} {M : Type w}
variable [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A] [IsSimpleRing A]
variable [AddCommGroup M] [Module A M] [IsSimpleModule A M]

namespace IsSimpleModule

/-- If `M` is a simple left `A`-module, then every nonzero `A`-endomorphism of
`M` is a unit, so `Module.End A M` is a skew field. -/
@[stacks 074E]
theorem end_isUnit_of_ne_zero
    {A : Type v} {M : Type w} [Ring A] [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    (f : Module.End A M) (hf : f ≠ 0) :
    IsUnit f := by
  exact (Module.End.isUnit_iff f).2 (f.bijective_of_ne_zero hf)

variable [Module k M] [IsScalarTower k A M]

omit [IsSimpleRing A] in
/-- For a simple left `A`-module `M`, the endomorphism skew field
`Module.End A M` is finite-dimensional over `k`. -/
@[stacks 074E "(5) part 2"]
instance finiteDimensional_end :
    FiniteDimensional k (Module.End A M) := by
  let _ : FiniteDimensional k M :=
    Module.Finite.of_isSimpleModule k A M
  exact FiniteDimensional.of_injective (LinearMap.restrictScalarsₗ (S := A) (M := M) (N := M) (R := k) (R₁ := k))
    (LinearMap.restrictScalars_injective k)

end IsSimpleModule

def centerToModuleEndCenter
    (R : Type v) (M : Type w) [DivisionRing R] [AddCommGroup M] [Module R M] :
    Subring.center R →+* Subring.center (Module.End R M) where
  toFun z := by
    let hz : (z : R) ∈ Set.center R := by
      rw [Semigroup.mem_center_iff]
      exact Subring.mem_center_iff.mp z.2
    exact ⟨Module.End.smulLeft z.1 hz, by
      change Module.End.smulLeft z.1 hz ∈ Set.center (Module.End R M)
      exact (Module.End.mem_center_iff).2 ⟨z.1, hz, rfl⟩⟩
  map_one' := by
    apply Subtype.ext
    ext m
    change (1 : R) • m = m
    simp
  map_mul' x y := by
    apply Subtype.ext
    ext m
    change ((x : R) * (y : R)) • m = (x : R) • ((y : R) • m)
    simp [mul_smul]
  map_zero' := by
    apply Subtype.ext
    ext m
    change (0 : R) • m = 0
    simp
  map_add' x y := by
    apply Subtype.ext
    ext m
    change ((x : R) + (y : R)) • m = (x : R) • m + (y : R) • m
    simp [add_smul]

noncomputable def centerModuleEndEquiv
    (R : Type v) (M : Type w) [DivisionRing R] [AddCommGroup M] [Module R M] [Nontrivial M] :
    Subring.center R ≃+* Subring.center (Module.End R M) :=
  RingEquiv.ofBijective (centerToModuleEndCenter R M) <| by
    constructor
    · intro x y hxy
      apply Subtype.ext
      obtain ⟨m, hm⟩ := exists_ne (0 : M)
      exact smul_left_injective R hm <| by
        exact congrArg (fun z : Subring.center (Module.End R M) ↦ z.1 m) hxy
    · intro f
      have hf : (f : Module.End R M) ∈ Set.center (Module.End R M) := by
        rw [Semigroup.mem_center_iff]
        exact Subring.mem_center_iff.mp f.2
      rcases (Module.End.mem_center_iff).1 hf with ⟨r, hr, hfr⟩
      refine ⟨⟨r, by
        rw [Subring.mem_center_iff]
        exact Semigroup.mem_center_iff.mp hr⟩, ?_⟩
      apply Subtype.ext
      simpa [centerToModuleEndCenter] using hfr.symm

theorem IsSimpleModule.moduleFinite_over_end
    (A : Type v) (M : Type w)
    [Ring A] [IsSimpleRing A] [IsArtinianRing A]
    [AddCommGroup M] [Module A M] [IsSimpleModule A M] :
    Module.Finite (Module.End A M) M := by
  obtain ⟨n, ⟨e'⟩⟩ := IsSimpleModule.nonempty_linearEquiv_fin_fun (A := A) (M := M) (N := A)
  let v : Fin n → M := e' (1 : A)
  have hspan : Submodule.span (Module.End A M) (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    let p : A →ₗ[A] M :=
      { toFun := fun a ↦ a • x
        map_add' := fun _ _ ↦ by simp [add_smul]
        map_smul' := fun a b ↦ by simp [mul_smul] }
    let g : (Fin n → M) →ₗ[A] M := p.comp e'.symm.toLinearMap
    refine (Submodule.mem_span_range_iff_exists_fun (Module.End A M)).2 ?_
    refine ⟨fun i ↦ g.comp (LinearMap.single A (fun _ : Fin n ↦ M) i), ?_⟩
    calc
      ∑ i, (g.comp (LinearMap.single A (fun _ : Fin n ↦ M) i) : Module.End A M) • v i
          = ∑ i, g (Pi.single i (v i)) := by
              simp [LinearMap.comp_apply]
      _ = g (∑ i, Pi.single i (v i)) := by rw [map_sum]
      _ = g (e' (1 : A)) := by
            congr
            ext i
            simp [v]
      _ = x := by simp [g, p]
  let _ : Module.Finite (Module.End A M) (Fin n → Module.End A M) :=
    Module.Finite.of_basis (Pi.basisFun (Module.End A M) (Fin n))
  exact Module.Finite.of_surjective
    (Fintype.linearCombination (Module.End A M) v)
    ((span_range_eq_top_iff_surjective_fintypeLinearCombination (Module.End A M) v).1
      hspan)

noncomputable def IsSimpleModule.doubleCentralizerRingEquiv
    (A : Type v) (M : Type w) [Ring A] [IsSimpleRing A] [AddCommGroup M] [Module A M]
    [Nontrivial M] [IsSemisimpleModule A M] [Module.Finite (Module.End A M) M] :
    A ≃+* Module.End (Module.End A M) M :=
  RingEquiv.ofBijective (Module.toModuleEnd (Module.End A M) M)
    ⟨RingHom.injective _, Module.Finite.toModuleEnd_moduleEnd_surjective⟩

namespace IsSimpleModule

/-- The centers of `A` and `Module.End A M` are canonically ring-isomorphic. -/
@[stacks 074E]
noncomputable def centerEquiv
    {A : Type v} {M : Type w} [Ring A] [IsSimpleRing A]
    [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    [IsArtinianRing A] :
    Subring.center A ≃+* Subring.center (Module.End A M) := by
  classical
  let _ : Nontrivial M := IsSimpleModule.nontrivial A M
  let _ : DecidableEq (Module.End A M) := Classical.decEq _
  let _ : DivisionRing (Module.End A M) := Module.End.instDivisionRing
  let _ : IsSemisimpleRing A := IsSimpleRing.isSemisimpleRing_iff_isArtinianRing.mpr inferInstance
  let _ : Module.Finite (Module.End A M) M := IsSimpleModule.moduleFinite_over_end A M
  let e : A ≃+* Module.End (Module.End A M) M :=
    IsSimpleModule.doubleCentralizerRingEquiv A M
  exact (Subring.centerCongr e).trans <|
    (centerModuleEndEquiv (Module.End A M) M).symm

end IsSimpleModule

namespace IsSimpleModule

section FiniteModuleEndomorphisms

variable {k : Type u} {A : Type v} {M : Type w} {N : Type w'}
variable [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A] [IsSimpleRing A]
variable [AddCommGroup M] [Module A M] [IsSimpleModule A M]
variable [AddCommGroup N] [Module A N] [Module.Finite A N]
variable [Module k M] [IsScalarTower k A M]
variable [Module k N] [IsScalarTower k A N]

/-- For a finite left `A`-module `N`, the endomorphism ring `Module.End A N`
is `k`-algebra isomorphic to a matrix algebra over the skew field `Module.End A M`, where `M` is
any simple left `A`-module. -/
@[stacks 074E]
theorem end_algEquiv_matrix :
    ∃ n : ℕ, Nonempty (Module.End A N ≃ₐ[k] Matrix (Fin n) (Fin n) (Module.End A M)) := by
  let _ : IsArtinianRing A := IsArtinianRing.of_finite k A
  obtain ⟨n, ⟨e⟩⟩ :=
    nonempty_linearEquiv_fin_fun (A := A) (M := M) (N := N)
  refine ⟨n, ?_⟩
  exact ⟨(e.conjAlgEquiv k).trans (endVecAlgEquivMatrixEnd (Fin n) k A M)⟩

end FiniteModuleEndomorphisms

end IsSimpleModule

end SimpleModuleEndomorphisms

section Wedderburn

open scoped Matrix.Module IsSimpleRing

variable (k : Type u) (A : Type v) [Field k] [Ring A] [Algebra k A]
    (n : ℕ) [NeZero n] (D : Type w) [DivisionRing D] [Algebra k D]
    (e : A ≃ₐ[k] Matrix (Fin n) (Fin n) D)

/-- A Wedderburn presentation identifies endomorphisms of the column module
with the opposite of the division algebra. -/
@[stacks 074E "(3) first part"]
noncomputable def Module.End.columnEquivOpposite (e : A ≃ₐ[k] Matrix (Fin n) (Fin n) D) :
    let : Module A (Fin n → D) := Module.compHom _ e.toRingEquiv.toRingHom
    Module.End A (Fin n → D) ≃ₐ[k] Dᵐᵒᵖ :=
  let : Module A (Fin n → D) := Module.compHom _ e.toRingEquiv.toRingHom
  (Module.End.equivOfCompatibleAction e (M := Fin n → D) (fun _ _ ↦ rfl)).trans
    (Module.End.matrixEquivOpposite k (Fin n) D)

namespace IsSimpleModule

variable (M : Type w') [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    [Module k M] [IsScalarTower k A M]

include e in
omit [Module k M] [IsScalarTower k A M] in
private theorem nonempty_equiv_column :
    let : Module A (Fin n → D) := Module.compHom _ e.toRingEquiv.toRingHom
    Nonempty (M ≃ₗ[A] (Fin n → D)) := by
  intro _
  have : IsSimpleRing A := .of_ringEquiv e.symm.toRingEquiv inferInstance
  have : IsArtinianRing A := e.symm.toRingEquiv.isArtinianRing
  have : IsSimpleModule A (Fin n → D) := IsSimpleModule.of_wedderburn k A D e
  exact IsSimpleModule.nonempty_linearEquiv

include e in
/-- The endomorphism algebra of any simple module determines the division factor. -/
theorem nonempty_endEquiv_opposite : Nonempty (Module.End A M ≃ₐ[k] Dᵐᵒᵖ) :=
  let : Module A (Fin n → D) := Module.compHom _ e.toRingEquiv.toRingHom
  ⟨((nonempty_equiv_column k A n D e M).some.conjAlgEquiv k).trans
    (Module.End.columnEquivOpposite k A n D e)⟩

include e in
theorem finrank_end_of_wedderburn :
    Module.finrank k (Module.End A M) = Module.finrank k D :=
  ((nonempty_endEquiv_opposite k A n D e M).some.toLinearEquiv.trans
    (MulOpposite.opLinearEquiv k (M := D)).symm).finrank_eq

include e in
theorem finrank_of_wedderburn [Module.Finite k D] :
    Module.finrank k M = n * Module.finrank k D := by
  let : Module A (Fin n → D) := Module.compHom _ e.toRingEquiv.toRingHom
  obtain ⟨f⟩ := nonempty_equiv_column k A n D e M
  simp only [(f.restrictScalars k).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Dimension of a simple algebra in terms of a simple module and its commutant. -/
@[stacks 074E "(5) part 4"]
theorem finrank_mul_finrank_end [IsSimpleRing A] [Module.Finite k A] :
    Module.finrank k A * Module.finrank k (Module.End A M) = Module.finrank k M ^ 2 := by
  have : IsArtinianRing A := IsArtinianRing.of_finite k A
  obtain ⟨n, hn, D, _, _, _, ⟨wdb⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite k A
  rw [wdb.toLinearEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin,
    finrank_end_of_wedderburn k A n D wdb M, finrank_of_wedderburn k A n D wdb M]
  ring

end IsSimpleModule

end Wedderburn
