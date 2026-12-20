/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/RingTheory/SimpleRing/Centralizer.lean
-/

module

public import ReasLib.Algebra.CentralSimple.Centralizer.DoubleCentralizer
public import Mathlib.Algebra.Field.IsField

/-! # Maximal commutative subalgebras and dimension -/

@[expose] public section

variable {F A : Type*} [Field F] [Ring A] [Algebra F A]

variable [Algebra.IsCentral F A] [IsSimpleRing A]

@[stacks 074V "(ii) ↔ (i)", stacks 074W]
lemma Subalgebra.isMaximal_comm_iff_finrank [Module.Finite F A] (L : Subalgebra F A)
    [IsMulCommutative L] [IsSimpleRing L] :
    Subalgebra.centralizer F (L : Set A) = L ↔
      Module.finrank F A = Module.finrank F L * Module.finrank F L := by
  refine ⟨fun hL ↦ ?_, fun hL ↦ ?_⟩
  · nth_rw 1 [← (Subalgebra.equivOfEq _ _ hL).toLinearEquiv.finrank_eq]
    exact L.finrank_centralizer_mul_finrank.symm
  · have h : Module.finrank F L = Module.finrank F (Subalgebra.centralizer F (L : Set A)) := by
      simpa [ne_of_gt (Module.finrank_pos (M := L))] using
        hL.symm.trans L.finrank_centralizer_mul_finrank.symm
    apply Subalgebra.toSubmodule_injective
    refine symm <| Submodule.eq_of_le_of_finrank_eq (Subalgebra.toSubmodule.le_iff_le.2 ?_) h
    exact Subalgebra.le_centralizer_iff_isMulCommutative L|>.2 inferInstance

namespace Subalgebra

variable (L : Subalgebra F A) [IsMulCommutative L]

open scoped IsMulCommutative

/-- The centralizer of a commutative subalgebra `L` is an `L`-algebra via the inclusion
`L ≤ C_A(L)`. -/
scoped instance instAlgebraCentralizer : Algebra L (Subalgebra.centralizer F (L : Set A)) :=
  RingHom.toAlgebra' (Subalgebra.inclusion ((le_centralizer_iff_isMulCommutative L).2
    inferInstance)).toRingHom fun l c ↦ Subtype.ext <|
    (Subalgebra.mem_centralizer_iff F).1 c.2 l.1 l.2

/-- The centralizer of a commutative simple subalgebra `L` of a finite-dimensional central
simple algebra is central over `L`: by the double centralizer theorem, anything commuting
with all of `C_A(L)` already lies in `L`. -/
scoped instance isCentral_centralizer [FiniteDimensional F A] [IsSimpleRing L] :
    Algebra.IsCentral L (Subalgebra.centralizer F (L : Set A)) where
  out z hz := by
    rw [Subalgebra.mem_center_iff] at hz
    have hzA : (z : A) ∈ Subalgebra.centralizer F
        (Subalgebra.centralizer F (L : Set A) : Set A) :=
      (Subalgebra.mem_centralizer_iff F).2 fun g hg ↦ congrArg Subtype.val (hz ⟨g, hg⟩)
    rw [L.centralizer_centralizer] at hzA
    exact Algebra.mem_bot.2 ⟨⟨(z : A), hzA⟩, rfl⟩

end Subalgebra


namespace Subalgebra

variable {k D : Type*} [Field k] [DivisionRing D] [Algebra k D] {K : Subalgebra k D}
  (hK : Maximal (fun L : Subalgebra k D ↦ IsMulCommutative L) K)

include hK

/-- Elements commuting with a maximal commutative subalgebra belong to it. -/
theorem mem_of_commutes_of_maximal {x : D} (hx : ∀ y ∈ K, y * x = x * y) : x ∈ K :=
  (K.maximal_comm_iff_self_centralizer.mp hK).le ((mem_centralizer_iff k).mpr hx)

/-- A maximal commutative subalgebra is closed under ambient inversion. -/
theorem inv_mem_of_maximal_commutative {x : D} (hx : x ∈ K) : x⁻¹ ∈ K := by
  apply mem_of_commutes_of_maximal hK
  intro y hy
  have : IsMulCommutative K := hK.1
  exact (show Commute y x from setLike_mul_comm hy hx).inv_right₀

/-- A maximal commutative subalgebra is a field. -/
theorem isField_of_maximal_commutative : IsField K := by
  have : IsMulCommutative K := hK.1
  refine ⟨⟨0, 1, zero_ne_one⟩, fun a b ↦ Subtype.ext <| setLike_mul_comm a.2 b.2, ?_⟩
  intro a ha
  refine ⟨⟨(a : D)⁻¹, inv_mem_of_maximal_commutative hK a.2⟩, ?_⟩
  apply Subtype.ext
  exact mul_inv_cancel₀ fun h ↦ ha <| Subtype.ext h

end Subalgebra
