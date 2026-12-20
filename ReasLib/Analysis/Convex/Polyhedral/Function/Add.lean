/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Xinyi Guo, Siyuan Shao, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Polyhedral.Function
public import ReasLib.Analysis.Convex.ProperFunctionOn
import ReasLib.Analysis.Convex.FunctionOnOperations
import ReasLib.Analysis.Convex.Polyhedral.CoordinateOperations
import ReasLib.Analysis.Convex.Polyhedral.LinearMap
import ReasLib.Analysis.InnerProductSpace.EuclideanSpace.Blocks
import ReasLib.Data.EReal.RealBounds

/-!
# Addition of polyhedral convex functions

The pointwise sum of two proper polyhedral convex functions is polyhedral.
The epigraph of the sum is a linear image of the constraints that put each of
two real height variables above its corresponding function value at the same
point. The image adds the heights.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 19.
-/

public section

/-- A real upper bound on the sum of two proper function values splits into
real upper bounds on the summands with the same total. -/
private lemma splitRealUpperBound
    {n : ℕ} {f₁ f₂ : (Fin n → ℝ) → EReal}
    (hproper₁ : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f₁)
    (hproper₂ : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f₂)
    {x : Fin n → ℝ} {μ : ℝ}
    (hsum : f₁ x + f₂ x ≤ (μ : EReal)) :
    ∃ μ₁ μ₂ : ℝ, f₁ x ≤ (μ₁ : EReal) ∧ f₂ x ≤ (μ₂ : EReal) ∧ μ₁ + μ₂ = μ := by
  have hx_univ : x ∈ (Set.univ : Set (Fin n → ℝ)) := by
    simp
  have hf₁bot : f₁ x ≠ (⊥ : EReal) :=
    hproper₁.2.2 x hx_univ
  have hf₂bot : f₂ x ≠ (⊥ : EReal) :=
    hproper₂.2.2 x hx_univ
  exact
    EReal.exists_real_split_of_add_le_coe
      (ha_bot := hf₁bot) (hb_bot := hf₂bot) (hab := hsum)

/-- Adding real upper bounds on two extended-real function values bounds their sum. -/
private lemma addRealUpperBounds
    {n : ℕ} {f₁ f₂ : (Fin n → ℝ) → EReal} {x : Fin n → ℝ} {μ₁ μ₂ : ℝ}
    (hμ₁ : f₁ x ≤ (μ₁ : EReal))
    (hμ₂ : f₂ x ≤ (μ₂ : EReal)) :
    f₁ x + f₂ x ≤ ((μ₁ + μ₂ : ℝ) : EReal) := by
  calc
    f₁ x + f₂ x ≤ (μ₁ : EReal) + (μ₂ : EReal) := add_le_add hμ₁ hμ₂
    _ = ((μ₁ + μ₂ : ℝ) : EReal) := by simp [EReal.coe_add]

/-- The pointwise sum of two proper polyhedral convex functions is polyhedral. -/
theorem IsPolyhedralConvexFunction.add_of_proper
    {n : ℕ} {f₁ f₂ : (Fin n → ℝ) → EReal}
    (hf₁poly : IsPolyhedralConvexFunction n f₁)
    (hf₂poly : IsPolyhedralConvexFunction n f₂)
    (hproper₁ : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f₁)
    (hproper₂ : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f₂) :
    IsPolyhedralConvexFunction n (fun x => f₁ x + f₂ x) := by
  refine ⟨?_, ?_⟩
  · exact convexFunctionOn_add_of_proper hproper₁ hproper₂
  · let μMap1 : (Fin (n + 2) → ℝ) →ₗ[ℝ] ℝ :=
      (LinearMap.proj (i := Fin.natAdd n (0 : Fin 2)) : (Fin (n + 2) → ℝ) →ₗ[ℝ] ℝ)
    let μMap2 : (Fin (n + 2) → ℝ) →ₗ[ℝ] ℝ :=
      (LinearMap.proj (i := Fin.natAdd n (1 : Fin 2)) : (Fin (n + 2) → ℝ) →ₗ[ℝ] ℝ)
    let L₁ : (Fin (n + 2) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
      LinearMap.pi (fun i : Fin (n + 1) =>
        Fin.lastCases
          μMap1
          (fun j : Fin n =>
            (LinearMap.proj (i := Fin.castAdd 2 j) : (Fin (n + 2) → ℝ) →ₗ[ℝ] ℝ))
          i)
    let L₂ : (Fin (n + 2) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
      LinearMap.pi (fun i : Fin (n + 1) =>
        Fin.lastCases
          μMap2
          (fun j : Fin n =>
            (LinearMap.proj (i := Fin.castAdd 2 j) : (Fin (n + 2) → ℝ) →ₗ[ℝ] ℝ))
          i)
    let B : (Fin (n + 2) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
      LinearMap.pi (fun i : Fin (n + 1) =>
        Fin.lastCases
          (μMap1 + μMap2)
          (fun j : Fin n =>
            (LinearMap.proj (i := Fin.castAdd 2 j) : (Fin (n + 2) → ℝ) →ₗ[ℝ] ℝ))
          i)
    let E₁ : Set (Fin (n + 1) → ℝ) :=
      ((fun p => prodLinearEquiv_append_coord (n := n) p) ''
        epigraph (Set.univ : Set (Fin n → ℝ)) f₁)
    let E₂ : Set (Fin (n + 1) → ℝ) :=
      ((fun p => prodLinearEquiv_append_coord (n := n) p) ''
        epigraph (Set.univ : Set (Fin n → ℝ)) f₂)
    let P : Set (Fin (n + 2) → ℝ) := (L₁ ⁻¹' E₁) ∩ (L₂ ⁻¹' E₂)
    have hE₁poly : IsPolyhedralConvexSet (n + 1) E₁ := by
      exact hf₁poly.2
    have hE₂poly : IsPolyhedralConvexSet (n + 1) E₂ := by
      exact hf₂poly.2
    have hPre₁ : IsPolyhedralConvexSet (n + 2) (L₁ ⁻¹' E₁) := by
      exact hE₁poly.linear_preimage L₁
    have hPre₂ : IsPolyhedralConvexSet (n + 2) (L₂ ⁻¹' E₂) := by
      exact hE₂poly.linear_preimage L₂
    have hPpoly : IsPolyhedralConvexSet (n + 2) P := by
      exact hPre₁.inter hPre₂
    have hImagePoly : IsPolyhedralConvexSet (n + 1) (B '' P) := by
      exact hPpoly.linear_image B
    have hcoord_castSucc :
        ∀ (x0 : Fin n → ℝ) (μ0 : ℝ) (j0 : Fin n),
          x0 j0 = (prodLinearEquiv_append_coord (n := n) (x0, μ0)) (Fin.castSucc j0) :=
      helperForTheorem_19_2_prodLinearEquivAppendCoord_castSucc (n := n)
    have hcoord_last :
        ∀ (x0 : Fin n → ℝ) (μ0 : ℝ),
          μ0 = (prodLinearEquiv_append_coord (n := n) (x0, μ0)) (Fin.last n) :=
      helperForTheorem_19_2_prodLinearEquivAppendCoord_last (n := n)
    have hTargetEq :
        ((fun p => prodLinearEquiv_append_coord (n := n) p) ''
          epigraph (Set.univ : Set (Fin n → ℝ)) (fun x => f₁ x + f₂ x)) =
        B '' P := by
      ext y
      constructor
      · rintro ⟨⟨x, μ⟩, hEpi, rfl⟩
        have hsum : f₁ x + f₂ x ≤ (μ : EReal) :=
          (mem_epigraph_univ_iff (f := fun x => f₁ x + f₂ x)).1 hEpi
        rcases splitRealUpperBound
          (hproper₁ := hproper₁) (hproper₂ := hproper₂) (hsum := hsum) with
          ⟨μ₁, μ₂, hμ₁, hμ₂, hμsum⟩
        let z : Fin (n + 2) → ℝ :=
          Fin.append x (Fin.cases μ₁ (fun _ : Fin 1 => μ₂))
        have hz_right : z (Fin.natAdd n (1 : Fin 2)) = μ₂ := by
          dsimp [z]
          simp only [Fin.append_right]
          simpa using
            (Fin.cases_succ (motive := fun _ : Fin 2 => ℝ)
              (zero := μ₁) (succ := fun _ : Fin 1 => μ₂) (i := (0 : Fin 1)))
        have hL₁z : L₁ z = prodLinearEquiv_append_coord (n := n) (x, μ₁) := by
          ext i
          refine Fin.lastCases ?_ ?_ i
          · calc
              L₁ z (Fin.last n) = z (Fin.natAdd n (0 : Fin 2)) := by
                simp [L₁, μMap1]
              _ = μ₁ := by simp [z]
              _ = (prodLinearEquiv_append_coord (n := n) (x, μ₁)) (Fin.last n) := by
                exact hcoord_last x μ₁
          · intro j
            calc
              L₁ z (Fin.castSucc j) = z (Fin.castAdd 2 j) := by
                simp [L₁]
              _ = x j := by simp [z]
              _ = (prodLinearEquiv_append_coord (n := n) (x, μ₁)) (Fin.castSucc j) := by
                exact hcoord_castSucc x μ₁ j
        have hL₂z : L₂ z = prodLinearEquiv_append_coord (n := n) (x, μ₂) := by
          ext i
          refine Fin.lastCases ?_ ?_ i
          · calc
              L₂ z (Fin.last n) = z (Fin.natAdd n (1 : Fin 2)) := by
                simp [L₂, μMap2]
              _ = μ₂ := hz_right
              _ = (prodLinearEquiv_append_coord (n := n) (x, μ₂)) (Fin.last n) := by
                exact hcoord_last x μ₂
          · intro j
            calc
              L₂ z (Fin.castSucc j) = z (Fin.castAdd 2 j) := by
                simp [L₂]
              _ = x j := by simp [z]
              _ = (prodLinearEquiv_append_coord (n := n) (x, μ₂)) (Fin.castSucc j) := by
                exact hcoord_castSucc x μ₂ j
        have hBz : B z = prodLinearEquiv_append_coord (n := n) (x, μ₁ + μ₂) := by
          ext i
          refine Fin.lastCases ?_ ?_ i
          · calc
              B z (Fin.last n) = z (Fin.natAdd n (0 : Fin 2)) + z (Fin.natAdd n (1 : Fin 2)) := by
                simp [B, μMap1, μMap2]
              _ = μ₁ + μ₂ := by simp [z, hz_right]
              _ = (prodLinearEquiv_append_coord (n := n) (x, μ₁ + μ₂)) (Fin.last n) := by
                exact hcoord_last x (μ₁ + μ₂)
          · intro j
            calc
              B z (Fin.castSucc j) = z (Fin.castAdd 2 j) := by
                simp [B]
              _ = x j := by simp [z]
              _ = (prodLinearEquiv_append_coord (n := n) (x, μ₁ + μ₂)) (Fin.castSucc j) := by
                exact hcoord_castSucc x (μ₁ + μ₂) j
        have hmemE₁ : L₁ z ∈ E₁ := by
          have hpair : prodLinearEquiv_append_coord (n := n) (x, μ₁) ∈ E₁ := by
            exact ⟨(x, μ₁), (mem_epigraph_univ_iff (f := f₁)).2 hμ₁, rfl⟩
          simpa [hL₁z] using hpair
        have hmemE₂ : L₂ z ∈ E₂ := by
          have hpair : prodLinearEquiv_append_coord (n := n) (x, μ₂) ∈ E₂ := by
            exact ⟨(x, μ₂), (mem_epigraph_univ_iff (f := f₂)).2 hμ₂, rfl⟩
          simpa [hL₂z] using hpair
        have hBy : B z = prodLinearEquiv_append_coord (n := n) (x, μ) := by
          simpa [hμsum] using hBz
        exact ⟨z, ⟨hmemE₁, hmemE₂⟩, hBy⟩
      · rintro ⟨z, hzP, hzy⟩
        rcases hzP with ⟨hz₁, hz₂⟩
        let xz : Fin n → ℝ := fun i => z (Fin.castAdd 2 i)
        let μ₁z : ℝ := z (Fin.natAdd n (0 : Fin 2))
        let μ₂z : ℝ := z (Fin.natAdd n (1 : Fin 2))
        have hL₁z : L₁ z = prodLinearEquiv_append_coord (n := n) (xz, μ₁z) := by
          ext i
          refine Fin.lastCases ?_ ?_ i
          · calc
              L₁ z (Fin.last n) = z (Fin.natAdd n (0 : Fin 2)) := by
                simp [L₁, μMap1]
              _ = μ₁z := by simp [μ₁z]
              _ = (prodLinearEquiv_append_coord (n := n) (xz, μ₁z)) (Fin.last n) := by
                exact hcoord_last xz μ₁z
          · intro j
            calc
              L₁ z (Fin.castSucc j) = z (Fin.castAdd 2 j) := by
                simp [L₁]
              _ = xz j := by simp [xz]
              _ = (prodLinearEquiv_append_coord (n := n) (xz, μ₁z)) (Fin.castSucc j) := by
                exact hcoord_castSucc xz μ₁z j
        have hL₂z : L₂ z = prodLinearEquiv_append_coord (n := n) (xz, μ₂z) := by
          ext i
          refine Fin.lastCases ?_ ?_ i
          · calc
              L₂ z (Fin.last n) = z (Fin.natAdd n (1 : Fin 2)) := by
                simp [L₂, μMap2]
              _ = μ₂z := by simp [μ₂z]
              _ = (prodLinearEquiv_append_coord (n := n) (xz, μ₂z)) (Fin.last n) := by
                exact hcoord_last xz μ₂z
          · intro j
            calc
              L₂ z (Fin.castSucc j) = z (Fin.castAdd 2 j) := by
                simp [L₂]
              _ = xz j := by simp [xz]
              _ = (prodLinearEquiv_append_coord (n := n) (xz, μ₂z)) (Fin.castSucc j) := by
                exact hcoord_castSucc xz μ₂z j
        have hBz : B z = prodLinearEquiv_append_coord (n := n) (xz, μ₁z + μ₂z) := by
          ext i
          refine Fin.lastCases ?_ ?_ i
          · calc
              B z (Fin.last n) = z (Fin.natAdd n (0 : Fin 2)) + z (Fin.natAdd n (1 : Fin 2)) := by
                simp [B, μMap1, μMap2]
              _ = μ₁z + μ₂z := by simp [μ₁z, μ₂z]
              _ = (prodLinearEquiv_append_coord (n := n) (xz, μ₁z + μ₂z)) (Fin.last n) := by
                exact hcoord_last xz (μ₁z + μ₂z)
          · intro j
            calc
              B z (Fin.castSucc j) = z (Fin.castAdd 2 j) := by
                simp [B]
              _ = xz j := by simp [xz]
              _ = (prodLinearEquiv_append_coord (n := n) (xz, μ₁z + μ₂z)) (Fin.castSucc j) := by
                exact hcoord_castSucc xz (μ₁z + μ₂z) j
        have hfx₁ : f₁ xz ≤ (μ₁z : EReal) := by
          rcases hz₁ with ⟨p, hpEpi, hpEq⟩
          have hpcoord :
              prodLinearEquiv_append_coord (n := n) p =
                prodLinearEquiv_append_coord (n := n) (xz, μ₁z) := by
            calc
              prodLinearEquiv_append_coord (n := n) p = L₁ z := hpEq
              _ = prodLinearEquiv_append_coord (n := n) (xz, μ₁z) := hL₁z
          have hpPair : p = (xz, μ₁z) :=
            (prodLinearEquiv_append_coord (n := n)).injective hpcoord
          have hpIneq : f₁ p.1 ≤ (p.2 : EReal) :=
            (mem_epigraph_univ_iff (f := f₁)).1 hpEpi
          simpa [hpPair] using hpIneq
        have hfx₂ : f₂ xz ≤ (μ₂z : EReal) := by
          rcases hz₂ with ⟨p, hpEpi, hpEq⟩
          have hpcoord :
              prodLinearEquiv_append_coord (n := n) p =
                prodLinearEquiv_append_coord (n := n) (xz, μ₂z) := by
            calc
              prodLinearEquiv_append_coord (n := n) p = L₂ z := hpEq
              _ = prodLinearEquiv_append_coord (n := n) (xz, μ₂z) := hL₂z
          have hpPair : p = (xz, μ₂z) :=
            (prodLinearEquiv_append_coord (n := n)).injective hpcoord
          have hpIneq : f₂ p.1 ≤ (p.2 : EReal) :=
            (mem_epigraph_univ_iff (f := f₂)).1 hpEpi
          simpa [hpPair] using hpIneq
        have hsum_le : f₁ xz + f₂ xz ≤ ((μ₁z + μ₂z : ℝ) : EReal) := by
          exact addRealUpperBounds (hμ₁ := hfx₁) (hμ₂ := hfx₂)
        have hycoord : y = prodLinearEquiv_append_coord (n := n) (xz, μ₁z + μ₂z) := by
          calc
            y = B z := hzy.symm
            _ = prodLinearEquiv_append_coord (n := n) (xz, μ₁z + μ₂z) := hBz
        refine
          ⟨(xz, μ₁z + μ₂z),
            (mem_epigraph_univ_iff (f := fun x => f₁ x + f₂ x)).2 hsum_le, ?_⟩
        simp [hycoord]
    have hpoly_target_coord :
        IsPolyhedralConvexSet (n + 1)
          ((fun p => prodLinearEquiv_append_coord (n := n) p) ''
            epigraph (Set.univ : Set (Fin n → ℝ)) (fun x => f₁ x + f₂ x)) := by
      simpa [hTargetEq] using hImagePoly
    exact hpoly_target_coord
