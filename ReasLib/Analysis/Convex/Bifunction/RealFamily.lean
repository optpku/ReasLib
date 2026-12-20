/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/
module

public import ReasLib.Analysis.Convex.Bifunction.RelativeFamily
import Mathlib.Topology.Algebra.Module.Equiv.Prod
import Mathlib.Tactic

/-!
# Families of real concave-convex bifunctions

This module treats real-valued bifunctions on products of open convex sets in finite-dimensional
real coordinate spaces. Each bifunction is concave in its first variable and convex in its second.

A pointwise bounded family has a common Lipschitz constant on each closed bounded subset of the
product. If a sequence converges pointwise to a prescribed concave-convex bifunction on a product
of dense subsets of the two factors, it converges pointwise to the same bifunction throughout
the product.

The proofs transfer the coordinate spaces to Euclidean spaces by continuous linear equivalences
and apply the corresponding results on relatively open convex sets.
-/

public section

open scoped Topology Pointwise

namespace Bifunction

private theorem relativelyOpenConvex_image
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) {S : Set E} (hS : IsOpen S) (hConv : Convex ℝ S) :
    IsRelativelyOpenConvex (e '' S) := by
  refine ⟨hConv.affine_image e.toLinearEquiv.toAffineEquiv.toAffineMap, ?_⟩
  exact (e.toHomeomorph.isOpenMap _ hS).preimage continuous_subtype_val

/-- A pointwise bounded family of real concave-convex kernels on an open convex coordinate
rectangle has a common Lipschitz constant on each closed bounded subset of the rectangle. -/
theorem equiLipschitzOn_pi_of_pointwiseBounded
    {I : Type*} {m n : ℕ}
    {C : Set (Fin m → ℝ)} {D : Set (Fin n → ℝ)}
    {K : I → (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    (hC_open : IsOpen C) (hD_open : IsOpen D)
    (hC_conv : Convex ℝ C) (hD_conv : Convex ℝ D)
    (hK : ∀ i, IsRealConcaveConvexOn C D (K i))
    (hBounded : Function.PointwiseBoundedOn (fun i => Function.uncurry (K i)) (C ×ˢ D))
    (S : Set ((Fin m → ℝ) × (Fin n → ℝ)))
    (hSsub : S ⊆ C ×ˢ D) (hSclosed : IsClosed S) (hSbounded : Bornology.IsBounded S) :
    Function.EquiLipschitzRelativeTo (fun i => Function.uncurry (K i)) S := by
  let eC := EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin m)
  let eD := EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin n)
  let e := eC.prodCongr eD
  let C₀ := eC.symm '' C
  let D₀ := eD.symm '' D
  let K₀ := fun i x y => K i (eC x) (eD y)
  have hC₀ := relativelyOpenConvex_image eC.symm hC_open hC_conv
  have hD₀ := relativelyOpenConvex_image eD.symm hD_open hD_conv
  have hK₀ : ∀ i, IsRealConcaveConvexOn C₀ D₀ (K₀ i) := by
    intro i
    constructor
    · rintro _ ⟨v, hv, rfl⟩
      change ConcaveOn ℝ C₀ (fun x => K i (eC x) (eD (eD.symm v)))
      rw [show C₀ = eC ⁻¹' C from eC.image_symm_eq_preimage C, eD.apply_symm_apply]
      exact ((hK i).1 v hv).comp_affineMap (g := eC.toLinearEquiv.toAffineEquiv.toAffineMap)
    · rintro _ ⟨u, hu, rfl⟩
      change ConvexOn ℝ D₀ (fun y => K i (eC (eC.symm u)) (eD y))
      rw [show D₀ = eD ⁻¹' D from eD.image_symm_eq_preimage D, eC.apply_symm_apply]
      exact ((hK i).2 u hu).comp_affineMap (g := eD.toLinearEquiv.toAffineEquiv.toAffineMap)
  have hBounded₀ : Function.PointwiseBoundedOn (fun i => Function.uncurry (K₀ i)) (C₀ ×ˢ D₀) := by
    rintro ⟨_, _⟩ ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩
    simpa [K₀, Function.uncurry] using hBounded (u, v) ⟨hu, hv⟩
  let S₀ := e.symm '' S
  have hS₀ : S₀ ⊆ C₀ ×ˢ D₀ := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨⟨p.1, (hSsub hp).1, rfl⟩, ⟨p.2, (hSsub hp).2, rfl⟩⟩
  obtain ⟨L, hL⟩ := (family_bounds_of_concaveConvex hC₀ hD₀ hK₀
    ⟨C₀, D₀, Set.Subset.rfl, Set.Subset.rfl,
      fun _ hp => subset_convexHull ℝ _ (subset_closure hp), hBounded₀⟩
    S₀ hS₀ (e.symm.toHomeomorph.isClosedMap _ hSclosed)
    (e.symm.lipschitzWith.isBounded_image hSbounded)).2
  refine ⟨L * ‖e.symm.toContinuousLinearMap‖₊, fun i => ?_⟩
  have hComp := (hL i).comp (e.symm.lipschitzWith.lipschitzOnWith (s := S))
    (show Set.MapsTo e.symm S S₀ from fun p hp => ⟨p, hp, rfl⟩)
  have hEq : Function.uncurry (K₀ i) ∘ e.symm = Function.uncurry (K i) := by
    funext p
    change K i (eC (eC.symm p.1)) (eD (eD.symm p.2)) = K i p.1 p.2
    rw [eC.apply_symm_apply, eD.apply_symm_apply]
  rwa [hEq] at hComp

/-- Convergence to a prescribed kernel on a dense product gives a limit at each witness point. -/
private theorem existsLimits_on_denseProduct
    {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {C : Set E} {D : Set F}
    {K : E → F → ℝ}
    {KSeq : ℕ → E → F → ℝ}
    (hDense :
      ∃ C' : Set E,
        ∃ D' : Set F,
          C' ⊆ C ∧
          D' ⊆ D ∧
          C ⊆ closure C' ∧
          D ⊆ closure D' ∧
          ∀ u ∈ C', ∀ v ∈ D',
            Filter.Tendsto (fun i : ℕ => KSeq i u v) Filter.atTop (nhds (K u v))) :
    ∃ C' : Set E,
      ∃ D' : Set F,
        C' ⊆ C ∧
        D' ⊆ D ∧
        C ⊆ closure C' ∧
        D ⊆ closure D' ∧
        ∀ u ∈ C', ∀ v ∈ D', ∃ l : ℝ,
          Filter.Tendsto (fun i : ℕ => KSeq i u v) Filter.atTop (nhds l) := by
  rcases hDense with ⟨C', D', hC'sub, hD'sub, hCclosure, hDclosure, hDenseTendsto⟩
  refine ⟨C', D', hC'sub, hD'sub, hCclosure, hDclosure, ?_⟩
  intro u hu v hv
  -- Use the prescribed kernel value `K u v` as the witness limit on the dense product.
  exact ⟨K u v, hDenseTendsto u hu v hv⟩

/-- Two real concave-convex kernels on a relatively open convex rectangle that agree on a
dense product subset agree throughout the rectangle. -/
private theorem eqOn_product_of_denseEq
    {m n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin m))} {D : Set (EuclideanSpace ℝ (Fin n))}
    {K L : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hC : IsRelativelyOpenConvex C) (hD : IsRelativelyOpenConvex D)
    (hK : IsRealConcaveConvexOn C D K)
    (hL : IsRealConcaveConvexOn C D L)
    {C' : Set (EuclideanSpace ℝ (Fin m))} {D' : Set (EuclideanSpace ℝ (Fin n))}
    (hC'sub : C' ⊆ C) (hD'sub : D' ⊆ D)
    (hCclosure : C ⊆ closure C') (hDclosure : D ⊆ closure D')
    (hEqDense : ∀ u ∈ C', ∀ v ∈ D', L u v = K u v) :
    ∀ u ∈ C, ∀ v ∈ D, L u v = K u v := by
  have hLcont : ContinuousOn (Function.uncurry L) (C ×ˢ D) :=
    (Bifunction.continuousOn_and_lipschitzOn_of_concaveConvex (m := m) (n := n) (C := C) (D := D) (K := L) hC hD hL).1
  have hKcont : ContinuousOn (Function.uncurry K) (C ×ˢ D) :=
    (Bifunction.continuousOn_and_lipschitzOn_of_concaveConvex (m := m) (n := n) (C := C) (D := D) (K := K) hC hD hK).1
  have hEqDenseProd :
      Set.EqOn (Function.uncurry L) (Function.uncurry K) (C' ×ˢ D') := by
    intro p hp
    -- On the witness product, the two kernels agree by hypothesis.
    exact hEqDense p.1 hp.1 p.2 hp.2
  have hProdSub : C' ×ˢ D' ⊆ C ×ˢ D := by
    intro p hp
    exact ⟨hC'sub hp.1, hD'sub hp.2⟩
  have hProdClosure : C ×ˢ D ⊆ closure (C' ×ˢ D') := by
    intro p hp
    -- Density in each factor gives density of the product witness set.
    rw [closure_prod_eq]
    exact ⟨hCclosure hp.1, hDclosure hp.2⟩
  have hEqAll :
      Set.EqOn (Function.uncurry L) (Function.uncurry K) (C ×ˢ D) :=
    Set.EqOn.of_subset_closure hEqDenseProd hLcont hKcont hProdSub hProdClosure
  intro u hu v hv
  -- Evaluate the product-level equality at the requested point.
  simpa using (hEqAll (x := (u, v)) ⟨hu, hv⟩)

/-- Pointwise convergence of real concave-convex kernels to a prescribed concave-convex
kernel on a dense product extends to the entire open convex rectangle. -/
theorem pointwiseTendstoOn_of_tendstoOn_denseProduct
    {m n : ℕ}
    {C : Set (Fin m → ℝ)} {D : Set (Fin n → ℝ)}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {KSeq : ℕ → (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    (hC_open : IsOpen C) (hD_open : IsOpen D)
    (hC_conv : Convex ℝ C) (hD_conv : Convex ℝ D)
    (hK : IsRealConcaveConvexOn C D K)
    (hKSeq : ∀ i, IsRealConcaveConvexOn C D (KSeq i))
    (hDense :
      ∃ C' : Set (Fin m → ℝ),
        ∃ D' : Set (Fin n → ℝ),
          C' ⊆ C ∧
          D' ⊆ D ∧
          C ⊆ closure C' ∧
          D ⊆ closure D' ∧
          ∀ u ∈ C', ∀ v ∈ D',
            Filter.Tendsto (fun i : ℕ => KSeq i u v) Filter.atTop (nhds (K u v))) :
    ∀ u ∈ C, ∀ v ∈ D,
      Filter.Tendsto (fun i : ℕ => KSeq i u v) Filter.atTop (nhds (K u v)) := by
  let e_m : EuclideanSpace ℝ (Fin m) ≃L[ℝ] (Fin m → ℝ) :=
    EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin m)
  let e_n : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) :=
    EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin n)
  let C0 : Set (EuclideanSpace ℝ (Fin m)) := e_m.symm '' C
  let D0 : Set (EuclideanSpace ℝ (Fin n)) := e_n.symm '' D
  let K0 : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x y => K (e_m x) (e_n y)
  let KSeq0 : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i x y => KSeq i (e_m x) (e_n y)
  have hC0 : IsRelativelyOpenConvex C0 :=
    relativelyOpenConvex_image e_m.symm hC_open hC_conv
  have hD0 : IsRelativelyOpenConvex D0 :=
    relativelyOpenConvex_image e_n.symm hD_open hD_conv
  have hC0_pre : C0 = (e_m ⁻¹' C) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨e_m x, hx, e_m.symm_apply_apply x⟩
  have hD0_pre : D0 = (e_n ⁻¹' D) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨e_n x, hx, e_n.symm_apply_apply x⟩
  have hK0 : IsRealConcaveConvexOn C0 D0 K0 := by
    constructor
    · intro y hy
      rcases hy with ⟨v, hv, rfl⟩
      have hConc : ConcaveOn ℝ C (fun x => K x v) := hK.1 v hv
      have hConc' :=
        ConcaveOn.comp_affineMap
          (g := e_m.toLinearEquiv.toAffineEquiv.toAffineMap) (s := C) hConc
      dsimp [K0]
      rw [hC0_pre, e_n.apply_symm_apply]
      exact hConc'
    · intro x hx
      rcases hx with ⟨u, hu, rfl⟩
      have hConv : ConvexOn ℝ D (fun y => K u y) := hK.2 u hu
      have hConv' :=
        ConvexOn.comp_affineMap
          (g := e_n.toLinearEquiv.toAffineEquiv.toAffineMap) (s := D) hConv
      dsimp [K0]
      rw [hD0_pre, e_m.apply_symm_apply]
      exact hConv'
  have hKSeq0 : ∀ i, IsRealConcaveConvexOn C0 D0 (KSeq0 i) := by
    intro i
    constructor
    · intro y hy
      rcases hy with ⟨v, hv, rfl⟩
      have hConc : ConcaveOn ℝ C (fun x => KSeq i x v) := (hKSeq i).1 v hv
      have hConc' :=
        ConcaveOn.comp_affineMap
          (g := e_m.toLinearEquiv.toAffineEquiv.toAffineMap) (s := C) hConc
      dsimp [KSeq0]
      rw [hC0_pre, e_n.apply_symm_apply]
      exact hConc'
    · intro x hx
      rcases hx with ⟨u, hu, rfl⟩
      have hConv : ConvexOn ℝ D (fun y => KSeq i u y) := (hKSeq i).2 u hu
      have hConv' :=
        ConvexOn.comp_affineMap
          (g := e_n.toLinearEquiv.toAffineEquiv.toAffineMap) (s := D) hConv
      dsimp [KSeq0]
      rw [hD0_pre, e_m.apply_symm_apply]
      exact hConv'
  rcases hDense with ⟨C', D', hC'sub, hD'sub, hCclosure, hDclosure, hDenseTendsto⟩
  let C0' : Set (EuclideanSpace ℝ (Fin m)) := e_m.symm '' C'
  let D0' : Set (EuclideanSpace ℝ (Fin n)) := e_n.symm '' D'
  have hC0'sub : C0' ⊆ C0 := by
    intro x hx
    rcases hx with ⟨u, hu, rfl⟩
    exact ⟨u, hC'sub hu, rfl⟩
  have hD0'sub : D0' ⊆ D0 := by
    intro y hy
    rcases hy with ⟨v, hv, rfl⟩
    exact ⟨v, hD'sub hv, rfl⟩
  have hC0closure : C0 ⊆ closure C0' := by
    intro x hx
    rcases hx with ⟨u, hu, rfl⟩
    have hClosureImage : e_m.symm '' closure C' = closure C0' := by
      simpa [C0'] using (e_m.symm.toHomeomorph.image_closure C')
    rw [← hClosureImage]
    exact ⟨u, hCclosure hu, rfl⟩
  have hD0closure : D0 ⊆ closure D0' := by
    intro y hy
    rcases hy with ⟨v, hv, rfl⟩
    have hClosureImage : e_n.symm '' closure D' = closure D0' := by
      simpa [D0'] using (e_n.symm.toHomeomorph.image_closure D')
    rw [← hClosureImage]
    exact ⟨v, hDclosure hv, rfl⟩
  have hDense0Prescribed :
      ∃ Cw : Set (EuclideanSpace ℝ (Fin m)),
        ∃ Dw : Set (EuclideanSpace ℝ (Fin n)),
          Cw ⊆ C0 ∧
          Dw ⊆ D0 ∧
          C0 ⊆ closure Cw ∧
          D0 ⊆ closure Dw ∧
          ∀ u ∈ Cw, ∀ v ∈ Dw,
            Filter.Tendsto (fun i : ℕ => KSeq0 i u v) Filter.atTop (nhds (K0 u v)) := by
    refine ⟨C0', D0', hC0'sub, hD0'sub, hC0closure, hD0closure, ?_⟩
    intro u hu v hv
    rcases hu with ⟨u0, hu0, rfl⟩
    rcases hv with ⟨v0, hv0, rfl⟩
    -- On the transported dense product, the original dense convergence hypothesis reads exactly
    -- as convergence of `KSeq0` to `K0`.
    simpa [KSeq0, K0] using hDenseTendsto u0 hu0 v0 hv0
  have hDenseWitness :
      ∃ Cw : Set (EuclideanSpace ℝ (Fin m)),
        ∃ Dw : Set (EuclideanSpace ℝ (Fin n)),
          Cw ⊆ C0 ∧
          Dw ⊆ D0 ∧
          C0 ⊆ closure Cw ∧
          D0 ⊆ closure Dw ∧
          ∀ u ∈ Cw, ∀ v ∈ Dw, ∃ l : ℝ,
            Filter.Tendsto (fun i : ℕ => KSeq0 i u v) Filter.atTop (nhds l) :=
    existsLimits_on_denseProduct
      (K := K0) (KSeq := KSeq0) hDense0Prescribed
  rcases
      Bifunction.exists_locallyUniform_limit_of_dense_tendsto
        (m := m) (n := n) (C := C0) (D := D0) (KSeq := KSeq0) hC0 hD0 hKSeq0 hDenseWitness with
    ⟨Kext0, hKext0, hKext0Tendsto, _hUniform⟩
  have hEqDense0 :
      ∀ u ∈ C0', ∀ v ∈ D0', Kext0 u v = K0 u v := by
    intro u hu v hv
    rcases hu with ⟨u0, hu0, rfl⟩
    rcases hv with ⟨v0, hv0, rfl⟩
    -- The transported dense witness still prescribes the limit uniquely.
    exact tendsto_nhds_unique
      (by
        simpa [KSeq0, K0] using
          hKext0Tendsto (e_m.symm u0) ⟨u0, hC'sub hu0, rfl⟩ (e_n.symm v0) ⟨v0, hD'sub hv0, rfl⟩)
      (by simpa [KSeq0, K0] using hDenseTendsto u0 hu0 v0 hv0)
  have hEqAll0 :
      ∀ u ∈ C0, ∀ v ∈ D0, Kext0 u v = K0 u v :=
    eqOn_product_of_denseEq
      (C := C0) (D := D0) (K := K0) (L := Kext0)
      hC0 hD0 hK0 hKext0 hC0'sub hD0'sub hC0closure hD0closure hEqDense0
  intro u hu v hv
  have hu0 : e_m.symm u ∈ C0 := ⟨u, hu, rfl⟩
  have hv0 : e_n.symm v ∈ D0 := ⟨v, hv, rfl⟩
  -- Replace the transported auxiliary limit kernel by the transported prescribed kernel, then
  -- simplify back to the original coordinates.
  simpa [KSeq0, K0, hEqAll0 (e_m.symm u) hu0 (e_n.symm v) hv0] using
    hKext0Tendsto (e_m.symm u) hu0 (e_n.symm v) hv0

end Bifunction
