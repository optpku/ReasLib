/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Siyuan Shao, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.SupportFunction.Coordinate
import ReasLib.Analysis.Convex.HyperplaneSeparation
import ReasLib.Analysis.AffineSpace.Hyperplane
import ReasLib.LinearAlgebra.AffineSubspace.Direction
import ReasLib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith

/-!
# Support functions and affine subspaces

The finite support of an affine subspace in a direction is the negative
of the support in the opposite direction. For a nonempty convex set,
this identity in every finite support direction characterizes affine
subspaces.

On any nonempty set, the identity in a single direction makes the pairing
constant in that direction. The origin belongs to the affine span
exactly when all such constant pairings vanish.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 13.
-/

public section

open scoped Matrix

namespace SupportFunction

/-- On an affine subspace, if the support function is finite at `y`, then it is symmetric. -/
lemma coordinate_affineSubspace_symmetry {n : Nat}
    (A : AffineSubspace ℝ (Fin n → Real)) (hAne : (A : Set (Fin n → Real)).Nonempty)
    {y : Fin n → Real} (hy : coordinate (A : Set (Fin n → Real)) y ≠ ⊤) :
    -coordinate (A : Set (Fin n → Real)) (-y) =
      coordinate (A : Set (Fin n → Real)) y := by
  classical
  rcases hAne with ⟨x0, hx0A⟩
  set μ : Real := (coordinate (A : Set (Fin n → Real)) y).toReal
  have hsup_le :
      coordinate (A : Set (Fin n → Real)) y ≤ (μ : EReal) := by
    simpa [μ] using
      (EReal.le_coe_toReal
        (x := coordinate (A : Set (Fin n → Real)) y) hy)
  have hdot_le : ∀ x ∈ (A : Set (Fin n → Real)), (dotProduct x y : Real) ≤ μ :=
    (coordinate_le_coe_iff (A : Set (Fin n → Real)) y μ).1 hsup_le

  have hdir0 : ∀ v ∈ A.direction, dotProduct v y = 0 := by
    intro v hv
    by_contra hv0
    have hlt_or_gt : dotProduct v y < 0 ∨ 0 < dotProduct v y := lt_or_gt_of_ne hv0
    have hw :
        ∃ w ∈ A.direction, 0 < dotProduct w y := by
      cases hlt_or_gt with
      | inl hvneg =>
          refine ⟨-v, ?_, ?_⟩
          · simpa using A.direction.neg_mem hv
          · have : dotProduct (-v) y = -(dotProduct v y) := by
              calc
                dotProduct (-v) y = dotProduct y (-v) := by simp [dotProduct_comm]
                _ = -(dotProduct y v) := by simp [dotProduct_neg]
                _ = -(dotProduct v y) := by simp [dotProduct_comm]
            simpa [this] using (neg_pos.2 hvneg)
      | inr hvpos =>
          exact ⟨v, hv, hvpos⟩
    rcases hw with ⟨w, hwdir, hwpos⟩
    -- Translate along `w` to contradict the upper bound on `⟪x, y⟫`.
    set M : Real := (μ - dotProduct x0 y) + 1
    obtain ⟨m, hm⟩ := exists_nat_gt (M / dotProduct w y)
    have hm' : M < (m : Real) * dotProduct w y := (div_lt_iff₀ hwpos).1 hm
    have hwA : (m : Real) • w ∈ A.direction := A.direction.smul_mem (m : Real) hwdir
    have hxA : (m : Real) • w +ᵥ x0 ∈ A := AffineSubspace.vadd_mem_of_mem_direction (s := A) hwA hx0A
    have hx_le : (dotProduct ((m : Real) • w +ᵥ x0) y : Real) ≤ μ := hdot_le _ hxA
    have hx_gt : μ < dotProduct ((m : Real) • w +ᵥ x0) y := by
      have hdot :
          dotProduct ((m : Real) • w +ᵥ x0) y =
          (m : Real) * dotProduct w y + dotProduct x0 y := by
        -- `v +ᵥ p` is `v + p` in this model.
        simp [vadd_eq_add, smul_dotProduct]
      have hμ_lt : μ < M + dotProduct x0 y := by
        -- `M + ⟪x0,y⟫ = μ + 1`.
        dsimp [M]
        linarith
      have hM_lt :
          M + dotProduct x0 y < (m : Real) * dotProduct w y + dotProduct x0 y := by
        -- `hm' : M < m * ⟪w,y⟫`; add `⟪x0,y⟫` to both sides and normalize.
        have := add_lt_add_left hm' (dotProduct x0 y)
        simpa [add_assoc, add_left_comm, add_comm] using this
      have hlt : μ < (m : Real) * dotProduct w y + dotProduct x0 y := lt_trans hμ_lt hM_lt
      simpa [hdot] using hlt
    exact (not_lt_of_ge hx_le) hx_gt

  have hdot_eq : ∀ x ∈ (A : Set (Fin n → Real)), dotProduct x y = dotProduct x0 y := by
    intro x hxA
    have hx_dir : x - x0 ∈ A.direction := by
      have : x -ᵥ x0 ∈ A.direction := AffineSubspace.vsub_mem_direction hxA hx0A
      simpa [vsub_eq_sub] using this
    have hx0 : dotProduct (x - x0) y = 0 := hdir0 (x - x0) hx_dir
    -- Expand `dotProduct (x - x0) y = dotProduct x y - dotProduct x0 y`.
    have hsub : dotProduct (x - x0) y = dotProduct x y - dotProduct x0 y := by
      have hneg : dotProduct (-x0) y = -dotProduct x0 y := by
        calc
          dotProduct (-x0) y = dotProduct y (-x0) := by simp [dotProduct_comm]
          _ = -(dotProduct y x0) := by simp [dotProduct_neg]
          _ = -(dotProduct x0 y) := by simp [dotProduct_comm]
      calc
        dotProduct (x - x0) y = dotProduct (x + (-x0)) y := by simp [sub_eq_add_neg]
        _ = dotProduct x y + dotProduct (-x0) y := by simp
        _ = dotProduct x y - dotProduct x0 y := by simp [hneg, sub_eq_add_neg]
    have : dotProduct x y - dotProduct x0 y = 0 := by simpa [hsub] using hx0
    linarith

  have hsupp_y :
      coordinate (A : Set (Fin n → Real)) y = ((dotProduct x0 y : Real) : EReal) := by
    exact le_antisymm ((coordinate_le_coe_iff _ _ _).2 (fun x hx => (hdot_eq x hx).le))
      (coe_dotProduct_le_coordinate hx0A)

  have hsupp_neg_y :
      coordinate (A : Set (Fin n → Real)) (-y) = ((dotProduct x0 (-y) : Real) : EReal) := by
    have hdot_eq_neg : ∀ x ∈ (A : Set (Fin n → Real)), dotProduct x (-y) = dotProduct x0 (-y) := by
      intro x hx
      have hxy : dotProduct x y = dotProduct x0 y := hdot_eq x hx
      have : -dotProduct x y = -dotProduct x0 y := congrArg Neg.neg hxy
      simpa [dotProduct_neg] using this
    exact le_antisymm ((coordinate_le_coe_iff _ _ _).2 (fun x hx => (hdot_eq_neg x hx).le))
      (coe_dotProduct_le_coordinate hx0A)

  -- Conclude by evaluating the constant dot products.
  simp [hsupp_y, hsupp_neg_y, dotProduct_neg]

/-- A nonempty convex set is affine exactly when its coordinate support below positive
infinity is the negative of its support in the opposite direction. -/
lemma exists_affineSubspace_iff_coordinate_symmetry {n : Nat} {C : Set (Fin n → Real)}
    (hCconv : Convex ℝ C) (hCne : C.Nonempty) :
    (∃ A : AffineSubspace ℝ (Fin n → Real), (A : Set (Fin n → Real)) = C) ↔
      ∀ y : Fin n → Real,
        coordinate C y ≠ ⊤ →
          -coordinate C (-y) = coordinate C y := by
  classical
  constructor
  · rintro ⟨A, rfl⟩
    intro y hy
    have hAne : (A : Set (Fin n → Real)).Nonempty := hCne
    exact coordinate_affineSubspace_symmetry (n := n) (A := A) hAne hy
  · intro hsym
    refine ⟨affineSpan ℝ C, ?_⟩
    refine le_antisymm ?_ (subset_affineSpan (k := ℝ) (s := C))
    · intro z hz_span
      by_contra hzC
      have hzC' : z ∉ C := hzC
      rcases cor11_5_2_exists_hyperplaneSeparatesProperly_point (n := n) (C := C) (a := z) hCne
            hCconv hzC' with
        ⟨H, hsep⟩
      rcases hyperplaneSeparatesProperly_oriented n H ({z} : Set (Fin n → Real)) C hsep with
        ⟨b, β, _hb0, hHdef, hz_ge, hC_le, hnot⟩
      have hsupp_le : coordinate C b ≤ (β : EReal) := by
        exact
          (coordinate_le_coe_iff C b β).2 hC_le
      have hsupp_ne_top : coordinate C b ≠ ⊤ := by
        intro htop
        simp [htop] at hsupp_le
      have hsymb :
          -coordinate C (-b) = coordinate C b := hsym b hsupp_ne_top
      have hsupp_neg : coordinate C (-b) = -coordinate C b := by
        have := congrArg (fun z : EReal => -z) hsymb
        simpa [neg_neg] using this
      set μ : Real := (coordinate C b).toReal
      have hsupp_leμ : coordinate C b ≤ (μ : EReal) := by
        simpa [μ] using (EReal.le_coe_toReal (x := coordinate C b) hsupp_ne_top)
      have hdot_le : ∀ x ∈ C, (dotProduct x b : Real) ≤ μ :=
        (coordinate_le_coe_iff C b μ).1 hsupp_leμ
      have hsupp_eq : (μ : EReal) = coordinate C b := by
        simpa [μ] using
          coordinate_coe_toReal hCne (y := b) hsupp_ne_top
      have hsupp_neg_eq : coordinate C (-b) = ((-μ : Real) : EReal) := by
        simp [hsupp_neg, hsupp_eq.symm]
      have hsupp_neg_le : coordinate C (-b) ≤ ((-μ : Real) : EReal) := by
        simp [hsupp_neg_eq]
      have hdot_neg_le : ∀ x ∈ C, (dotProduct x (-b) : Real) ≤ (-μ : Real) :=
        (coordinate_le_coe_iff C (-b) (-μ)).1
          hsupp_neg_le
      have hdot_ge : ∀ x ∈ C, (μ : Real) ≤ dotProduct x b := by
        intro x hx
        have hle' : (dotProduct x (-b) : Real) ≤ (-μ : Real) := hdot_neg_le x hx
        have : -dotProduct x b ≤ -μ := by
          simpa [dotProduct_neg] using hle'
        exact (neg_le_neg_iff).1 this
      have hdot_eq : ∀ x ∈ C, dotProduct x b = μ := by
        intro x hx
        exact le_antisymm (hdot_le x hx) (hdot_ge x hx)
      -- Package the constant level-set as an affine subspace.
      let Hμ : AffineSubspace ℝ (Fin n → Real) :=
        { carrier := {x : Fin n → Real | dotProduct x b = μ}
          smul_vsub_vadd_mem' := by
            intro c p1 p2 p3 hp1 hp2 hp3
            have hp1' : dotProduct p1 b = μ := by simpa using hp1
            have hp2' : dotProduct p2 b = μ := by simpa using hp2
            have hp3' : dotProduct p3 b = μ := by simpa using hp3
            have hp12 : dotProduct (p1 - p2) b = 0 := by
              have hsub : dotProduct (p1 - p2) b = dotProduct p1 b - dotProduct p2 b := by
                calc
                  dotProduct (p1 - p2) b = dotProduct b (p1 - p2) := by simp [dotProduct_comm]
                  _ = dotProduct b p1 - dotProduct b p2 := by
                    exact dotProduct_sub (u := b) (v := p1) (w := p2)
                  _ = dotProduct p1 b - dotProduct p2 b := by simp [dotProduct_comm]
              calc
                dotProduct (p1 - p2) b = dotProduct p1 b - dotProduct p2 b := hsub
                _ = μ - μ := by simp [hp1', hp2']
                _ = 0 := by simp
            have : dotProduct (c • (p1 - p2) + p3) b = μ := by
              simp [add_dotProduct, smul_dotProduct, hp12, hp3']
            simpa [vsub_eq_sub, vadd_eq_add] using this }
      have hC_Hμ : C ⊆ (Hμ : Set (Fin n → Real)) := by
        intro x hx
        exact hdot_eq x hx
      have hz_Hμ : z ∈ (Hμ : Set (Fin n → Real)) := by
        have hspan_le : affineSpan ℝ C ≤ Hμ :=
          (affineSpan_le (k := ℝ) (s := C) (Q := Hμ)).2 hC_Hμ
        exact hspan_le hz_span
      have hz_eq : dotProduct z b = μ := hz_Hμ
      have hβ_le : β ≤ dotProduct z b := by
        have : β ≤ (z ⬝ᵥ b) := by simpa using (hz_ge z (by simp))
        simpa using this
      have hμ_le_β : μ ≤ β := by
        have : (μ : EReal) ≤ (β : EReal) := by
          -- `coordinate C b ≤ β` and `coordinate C b = μ`.
          simpa [hsupp_eq.symm] using hsupp_le
        exact (EReal.coe_le_coe_iff.1 this)
      have hβ_eq_μ : β = μ := le_antisymm (by simpa [hz_eq] using hβ_le) hμ_le_β
      have hC_H : C ⊆ H := by
        intro u hu
        have huμ : dotProduct u b = μ := hdot_eq u hu
        have : dotProduct u b = β := by simpa [hβ_eq_μ] using huμ
        simp [hHdef, this]
      have hz_H : ({z} : Set (Fin n → Real)) ⊆ H := by
        intro u hu
        have hu_eq : u = z := by simpa using hu
        have hz_in : z ∈ H := by
          have : dotProduct z b = β := by simpa [hβ_eq_μ] using hz_eq
          simp [hHdef, this]
        simpa [hu_eq] using hz_in
      exact hnot ⟨hz_H, hC_H⟩

/-- Finite symmetric coordinate support in direction `y` on a nonempty set
forces the pairing with `y` to be constant on the set. -/
theorem exists_dotProduct_eq_const_of_coordinate_symmetry {n : Nat}
    {C : Set (Fin n → Real)} (hCne : C.Nonempty) {y : Fin n → Real}
    (hy : SupportFunction.coordinate C y ≠ ⊤)
    (hsymm : -(SupportFunction.coordinate C (-y)) = SupportFunction.coordinate C y) :
    ∃ μ : Real, ∀ x ∈ C, dotProduct x y = μ := by
  refine ⟨(coordinate C y).toReal, fun x hx => ?_⟩
  have hμ := coordinate_coe_toReal hCne hy
  have hle := coe_dotProduct_le_coordinate (p := y) hx
  have hge : coordinate C y ≤ ((dotProduct x y : ℝ) : EReal) := by
    rw [← hsymm, ← sInf_dotProduct_eq_neg_coordinate]
    exact sInf_le ⟨x, hx, rfl⟩
  exact EReal.coe_eq_coe_iff.1 ((le_antisymm hle hge).trans hμ.symm)

/-- The origin belongs to the affine span of a nonempty set exactly when
coordinate support vanishes in every direction where it equals the negative support in the opposite direction. -/
theorem zero_mem_affineSpan_iff_coordinate_symmetry {n : Nat}
    (C : Set (Fin n → Real)) (hCne : C.Nonempty) :
    (0 : Fin n → Real) ∈ (affineSpan ℝ C : Set (Fin n → Real)) ↔
      ∀ y : Fin n → Real,
        (-(SupportFunction.coordinate C (-y)) = SupportFunction.coordinate C y) →
          SupportFunction.coordinate C y = 0 := by
  classical
  constructor
  · intro h0span y hsymm
    have hy : coordinate C y ≠ ⊤ := by
      intro htop
      have hneg : -coordinate C (-y) = ⊤ := hsymm.trans htop
      exact coordinate_ne_bot_of_nonempty hCne (-y) (EReal.neg_eq_top_iff.mp hneg)
    obtain ⟨μ, hμ⟩ := exists_dotProduct_eq_const_of_coordinate_symmetry hCne hy hsymm
    obtain ⟨x, hx⟩ := hCne
    have hxA : x ∈ affineSpan ℝ C := subset_affineSpan ℝ C hx
    have hker := (dotProductLinear n y).affineSpan_direction_le_ker_of_eq_on
      (S := C) (b := μ) (fun _ hz => hμ _ hz)
    have heq := affineSubspace_subset_setOf_apply_eq_of_le_ker_direction
      (affineSpan ℝ C) hxA (dotProductLinear n y) hker h0span
    have hμ0 : μ = 0 := by
      have hzero : dotProduct (0 : Fin n → ℝ) y = dotProduct x y := heq
      simpa only [zero_dotProduct, hμ x hx] using hzero.symm
    apply le_antisymm
    · exact (coordinate_le_coe_iff C y 0).2 (fun z hz => le_of_eq ((hμ z hz).trans hμ0))
    · simpa only [hμ x hx, hμ0, EReal.coe_zero] using coe_dotProduct_le_coordinate (p := y) hx
  · intro hsymm0
    by_contra h0not
    rcases hCne with ⟨x0, hx0C⟩
    set A : AffineSubspace ℝ (Fin n → Real) := affineSpan ℝ C
    have hx0A : x0 ∈ (A : Set (Fin n → Real)) := subset_affineSpan (k := ℝ) (s := C) hx0C
    have hx0_not_dir : x0 ∉ A.direction := by
      intro hx0dir
      have h0A : (0 : Fin n → Real) ∈ (A : Set (Fin n → Real)) := by
        have hx0dir' : (-x0 : Fin n → Real) ∈ A.direction := A.direction.neg_mem hx0dir
        have : (-x0) +ᵥ x0 ∈ A := AffineSubspace.vadd_mem_of_mem_direction (s := A) hx0dir' hx0A
        simpa [vadd_eq_add] using this
      exact h0not h0A
    obtain ⟨f, hfx0, hdir⟩ := Submodule.exists_le_ker_of_notMem (p := A.direction) hx0_not_dir
    have hf0 : (f : Module.Dual ℝ (Fin n → Real)) ≠ 0 := by
      intro hf
      have : f x0 = 0 := by simp [hf]
      exact hfx0 this
    rcases dual_eq_dotProductLinear n (f := f) hf0 with ⟨b, hb0, hfb⟩
    have hAconst :
        (A : Set (Fin n → Real)) ⊆ {x : Fin n → Real | f x = f x0} :=
      affineSubspace_subset_setOf_apply_eq_of_le_ker_direction (A := A) hx0A (f := f) hdir
    have hconst : ∀ x ∈ C, dotProduct x b = dotProduct x0 b := by
      intro x hxC
      have hxA : x ∈ (A : Set (Fin n → Real)) := subset_affineSpan (k := ℝ) (s := C) hxC
      have hxEq : f x = f x0 := by
        have : x ∈ {x : Fin n → Real | f x = f x0} := hAconst hxA
        simpa using this
      -- Rewrite `f` as `dotProductLinear n b`.
      have hfx : f x = dotProduct x b := by
        have : f x = (dotProductLinear n b) x := by simp [hfb]
        simpa [dotProductLinear] using this
      have hfx0' : f x0 = dotProduct x0 b := by
        have : f x0 = (dotProductLinear n b) x0 := by simp [hfb]
        simpa [dotProductLinear] using this
      simpa [hfx, hfx0'] using congrArg (fun t => t) hxEq
    set β : Real := dotProduct x0 b
    have hβne : β ≠ 0 := by
      -- `f x0 = β` and `f x0 ≠ 0`.
      have : f x0 = β := by
        have : f x0 = (dotProductLinear n b) x0 := by simp [hfb]
        simpa [β, dotProductLinear] using this
      exact fun hβ0 => hfx0 (by simp [this, hβ0])
    have hsupp_b : coordinate C b = ((β : Real) : EReal) := by
      rw [coordinate_apply]
      refine le_antisymm ?_ ?_
      · refine sSup_le ?_
        rintro _ ⟨x, hxC, rfl⟩
        have : dotProduct x b = β := by simpa [β] using hconst x hxC
        simp [this]
      · refine le_sSup ?_
        exact ⟨x0, hx0C, by simp [β]⟩
    have hsupp_neg : coordinate C (-b) = ((-β : Real) : EReal) := by
      rw [coordinate_apply]
      refine le_antisymm ?_ ?_
      · refine sSup_le ?_
        rintro _ ⟨x, hxC, rfl⟩
        have : dotProduct x b = β := by simpa [β] using hconst x hxC
        simp [dotProduct_neg, this]
      · refine le_sSup ?_
        exact ⟨x0, hx0C, by simp [β, dotProduct_neg]⟩
    have hsymm : -(coordinate C (-b)) = coordinate C b := by
      simp [hsupp_b, hsupp_neg]
    have : coordinate C b = 0 := hsymm0 b hsymm
    have : (β : Real) = 0 := by
      have : ((β : Real) : EReal) = 0 := by simpa [hsupp_b] using this
      exact EReal.coe_eq_zero.1 this
    exact hβne this

end SupportFunction
