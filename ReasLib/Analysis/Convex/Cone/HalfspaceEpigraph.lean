/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yunfei Zhang, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.HalfspaceSystem
public import ReasLib.Analysis.Convex.Cone.VerticalHull
public import ReasLib.Analysis.Convex.SupportFunction.Coordinate
public import ReasLib.Analysis.Convex.FunctionClosure
import ReasLib.Analysis.Convex.Conjugate.Homogeneity
import ReasLib.Analysis.Convex.Sublinear.EReal
import ReasLib.Analysis.Convex.WithTopFunction
import ReasLib.Data.EReal.RealBounds
import Mathlib.Tactic.Linarith

/-!
# Epigraphs of feasible halfspace systems

The vertical cone of a system of coordinate halfspaces defines a function by taking
the infimum of the heights above each normal. For a feasible system, the closure
of the cone equals the epigraph of the convex closure of this height function and
the epigraph of the support function of the feasible set. In particular, the
normal and offset of any halfspace containing the feasible set lie in the closed
vertical cone.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 17.
-/

public section

open scoped Matrix Pointwise
open Topology

/-- The function `f(x*) = inf {μ* | (x*, μ*) ∈ K}` with values in `ℝ ∪ {+∞}`. -/
@[expose] noncomputable def infMuInCone {n : Nat} (Sstar : Set ((Fin n → Real) × Real)) (xStar : Fin n → Real) :
    WithTop Real :=
  sInf ((fun μ : Real => (μ : WithTop Real)) '' {μ : Real | (xStar, μ) ∈ coneK (n := n) Sstar})

/-- The height infimum in the cone, embedded into the extended reals by sending real heights
to themselves and the infinite height to `⊤`. -/
@[expose] noncomputable def infMuInConeEReal {n : Nat}
    (Sstar : Set ((Fin n → ℝ) × ℝ)) (xStar : Fin n → ℝ) : EReal :=
  match infMuInCone Sstar xStar with
  | (μ : ℝ) => (μ : EReal)
  | ⊤ => (⊤ : EReal)

private theorem infMuInConeEReal_eq_withTopToEReal {n : Nat}
    (Sstar : Set ((Fin n → ℝ) × ℝ)) (xStar : Fin n → ℝ) :
    infMuInConeEReal Sstar xStar = withTopToEReal (infMuInCone Sstar xStar) := by
  unfold infMuInConeEReal
  cases infMuInCone Sstar xStar <;> rfl

/-- The extended-real height infimum is never `⊥`. -/
lemma infMuInCone_embed_ne_bot {n : Nat} (Sstar : Set ((Fin n → ℝ) × ℝ)) :
    ∀ xStar : Fin n → ℝ, infMuInConeEReal Sstar xStar ≠ ⊥ := by
  intro xStar
  rw [infMuInConeEReal_eq_withTopToEReal]
  exact WithBot.coe_ne_bot

/-- The epigraph of the closure of the extended-real height function equals the closure
of that function's epigraph. -/
lemma epigraph_convexFunctionClosure_eq_closure_epigraph_of_infMuInCone {n : Nat}
    (Sstar : Set ((Fin n → ℝ) × ℝ)) :
    epigraph (S := Set.univ) (convexFunctionClosure (infMuInConeEReal Sstar)) =
      closure (epigraph (S := Set.univ) (infMuInConeEReal Sstar)) :=
  (epigraph_convexFunctionClosure_eq_closure_epigraph
    (f := infMuInConeEReal Sstar) (infMuInCone_embed_ne_bot Sstar)).1

/-- The cone `coneK` is contained in the coordinate support epigraph of the feasible set when that set is nonempty. -/
lemma coneK_subset_epigraph_coordinateSupport {n : Nat}
    (Sstar : Set ((Fin n → Real) × Real))
    (hC_ne : intersectionOfHalfspaces (n := n) Sstar ≠ (∅ : Set (Fin n → Real))) :
    (let C : Set (Fin n → Real) := intersectionOfHalfspaces (n := n) Sstar
    coneK (n := n) Sstar ⊆
      epigraph (S := (Set.univ : Set (Fin n → Real))) (SupportFunction.coordinate C)) := by
  classical
  intro C
  have hCne : C.Nonempty := Set.nonempty_iff_ne_empty.mpr hC_ne
  have hCconv : Convex ℝ C := convex_intersectionOfHalfspaces (n := n) Sstar
  have hpos :
      PositivelyHomogeneous (SupportFunction.coordinate C) :=
    (SupportFunction.coordinate_closedProperConvex_posHom C hCne hCconv).2.2
  have hsub :
      ∀ xStar₁ xStar₂ : Fin n → Real,
        SupportFunction.coordinate C (xStar₁ + xStar₂) ≤
          SupportFunction.coordinate C xStar₁ + SupportFunction.coordinate C xStar₂ :=
    SupportFunction.coordinate_subadditive C hCne hCconv
  let K : ConvexCone ℝ ((Fin n → Real) × Real) :=
    { carrier := epigraph (S := (Set.univ : Set (Fin n → Real))) (SupportFunction.coordinate C)
      smul_mem' := by
        intro c hc x hx
        rcases x with ⟨x, μ⟩
        have hle : SupportFunction.coordinate C x ≤ (μ : EReal) :=
          (mem_epigraph_univ_iff (f := SupportFunction.coordinate C)).1 hx
        have hmul : (c : EReal) * SupportFunction.coordinate C x ≤ ((c * μ : Real) : EReal) :=
          ereal_mul_le_mul_of_pos_left (t := c) hc hle
        have hle' : SupportFunction.coordinate C (c • x) ≤ ((c * μ : Real) : EReal) := by
          have hpos' := hpos x c hc
          simpa [hpos'] using hmul
        have hmem :
            (c • x, c * μ) ∈
              epigraph (S := (Set.univ : Set (Fin n → Real))) (SupportFunction.coordinate C) :=
          (mem_epigraph_univ_iff (f := SupportFunction.coordinate C)).2 hle'
        simpa [smul_eq_mul] using hmem
      add_mem' := by
        intro x hx y hy
        rcases x with ⟨x, μ⟩
        rcases y with ⟨y, ν⟩
        have hxle : SupportFunction.coordinate C x ≤ (μ : EReal) :=
          (mem_epigraph_univ_iff (f := SupportFunction.coordinate C)).1 hx
        have hyle : SupportFunction.coordinate C y ≤ (ν : EReal) :=
          (mem_epigraph_univ_iff (f := SupportFunction.coordinate C)).1 hy
        have hle :
            SupportFunction.coordinate C (x + y) ≤ ((μ + ν : Real) : EReal) := by
          calc
            SupportFunction.coordinate C (x + y) ≤
                SupportFunction.coordinate C x + SupportFunction.coordinate C y := hsub x y
            _ ≤ (μ : EReal) + (ν : EReal) := add_le_add hxle hyle
            _ = ((μ + ν : Real) : EReal) := by simp
        have hmem :
            (x + y, μ + ν) ∈
              epigraph (S := (Set.univ : Set (Fin n → Real))) (SupportFunction.coordinate C) :=
          (mem_epigraph_univ_iff (f := SupportFunction.coordinate C)).2 (by simpa using hle)
        simpa using hmem }
  have hadj :
      adjoinVertical (n := n) Sstar ⊆ (K : Set ((Fin n → Real) × Real)) := by
    intro p hp
    rcases hp with hp | hp
    · rcases p with ⟨y, μ⟩
      have hCdef : ∀ x ∈ C, x ⬝ᵥ y ≤ μ := by
        intro x hx
        have hx' : ∀ q ∈ Sstar, x ⬝ᵥ q.1 ≤ q.2 := by
          simpa [C, intersectionOfHalfspaces] using hx
        exact hx' ⟨y, μ⟩ hp
      have hle : SupportFunction.coordinate C y ≤ (μ : EReal) :=
        (SupportFunction.coordinate_le_coe_iff C y μ).2 hCdef
      exact (mem_epigraph_univ_iff (f := SupportFunction.coordinate C)).2 (by simpa using hle)
    · rcases hp with rfl
      have hle : SupportFunction.coordinate C (0 : Fin n → Real) ≤ (1 : EReal) :=
        (SupportFunction.coordinate_le_coe_iff C 0 1).2
          (by intro x hx; simp)
      exact (mem_epigraph_univ_iff (f := SupportFunction.coordinate C)).2 (by simpa using hle)
  have hhull :
      (ConvexCone.hull Real (adjoinVertical (n := n) Sstar) : Set ((Fin n → Real) × Real)) ⊆
        (K : Set ((Fin n → Real) × Real)) :=
    (ConvexCone.hull_min (C := K) hadj)
  intro p hp
  have hp' :
      p = 0 ∨
        p ∈ (ConvexCone.hull Real (adjoinVertical (n := n) Sstar) :
          Set ((Fin n → Real) × Real)) := by
    simpa [coneK, K] using! hp
  cases hp' with
  | inl h0 =>
      have hle0 : SupportFunction.coordinate C (0 : Fin n → Real) ≤ (0 : EReal) :=
        (SupportFunction.coordinate_le_coe_iff C 0 0).2
          (by intro x hx; simp)
      have hmem0 :
          (0 : (Fin n → Real) × Real) ∈
            epigraph (S := (Set.univ : Set (Fin n → Real))) (SupportFunction.coordinate C) :=
        (mem_epigraph_univ_iff (f := SupportFunction.coordinate C)).2 (by simpa using hle0)
      simpa [h0, K] using hmem0
  | inr hmem =>
      simpa [K] using (hhull hmem)

/-- For a feasible system, every real strict upper bound on the height infimum at `xStar`
exceeds some real height in the cone at `xStar`. -/
lemma exists_mu_mem_coneK_lt_of_infMuInCone_lt {n : Nat} (Sstar : Set ((Fin n → Real) × Real))
    (hC_ne : intersectionOfHalfspaces (n := n) Sstar ≠ (∅ : Set (Fin n → Real)))
    {xStar : Fin n → Real} {a : Real}
    (h : infMuInCone (n := n) Sstar xStar < (a : WithTop Real)) :
    ∃ μ : Real, μ < a ∧ (xStar, μ) ∈ coneK (n := n) Sstar := by
  classical
  let C : Set (Fin n → Real) := intersectionOfHalfspaces (n := n) Sstar
  have hCne : C.Nonempty := Set.nonempty_iff_ne_empty.mpr hC_ne
  set S : Set Real := { μ : Real | (xStar, μ) ∈ coneK (n := n) Sstar }
  set T : Set (WithTop Real) := (fun μ : Real => (μ : WithTop Real)) '' S
  have hT_nonempty : T.Nonempty := by
    by_cases hT : T = ∅
    · exfalso
      have htop : infMuInCone (n := n) Sstar xStar = (⊤ : WithTop Real) := by
        simp [infMuInCone, S, T, hT]
      have h' : False := by
        have h'' := h
        simp [htop] at h''
      exact h'
    · exact Set.nonempty_iff_ne_empty.2 hT
  rcases hT_nonempty with ⟨t, htT⟩
  rcases htT with ⟨μ0, hμ0S, rfl⟩
  have hS_nonempty : S.Nonempty := ⟨μ0, hμ0S⟩
  have hsubset :
      coneK (n := n) Sstar ⊆
        epigraph (S := (Set.univ : Set (Fin n → Real))) (SupportFunction.coordinate C) := by
    simpa [C] using (coneK_subset_epigraph_coordinateSupport (n := n) Sstar hC_ne)
  have hle0 : SupportFunction.coordinate C xStar ≤ (μ0 : EReal) := by
    have hmem0 :
        (xStar, μ0) ∈
          epigraph (S := (Set.univ : Set (Fin n → Real))) (SupportFunction.coordinate C) :=
      hsubset hμ0S
    exact (mem_epigraph_univ_iff (f := SupportFunction.coordinate C)).1 hmem0
  have hnotbot :
      SupportFunction.coordinate C xStar ≠ (⊥ : EReal) :=
    SupportFunction.coordinate_ne_bot_of_nonempty hCne xStar
  have hnot_top : SupportFunction.coordinate C xStar ≠ (⊤ : EReal) := by
    intro htop
    have hle : (⊤ : EReal) ≤ (μ0 : EReal) := by
      have hle' := hle0
      simp [htop] at hle'
    have hμ0 : (μ0 : EReal) = ⊤ := (top_le_iff).1 hle
    exact (EReal.coe_ne_top _ hμ0).elim
  cases hsf : SupportFunction.coordinate C xStar with
  | bot =>
      exact (hnotbot hsf).elim
  | top =>
      exact (hnot_top hsf).elim
  | coe a0 =>
      have hS_bdd : BddBelow S := by
        refine ⟨a0, ?_⟩
        intro μ hμS
        have hmem :
            (xStar, μ) ∈
              epigraph (S := (Set.univ : Set (Fin n → Real))) (SupportFunction.coordinate C) :=
          hsubset hμS
        have hle : SupportFunction.coordinate C xStar ≤ (μ : EReal) :=
          (mem_epigraph_univ_iff (f := SupportFunction.coordinate C)).1 hmem
        have hle' : (a0 : EReal) ≤ (μ : EReal) := by simpa [hsf] using hle
        exact (EReal.coe_le_coe_iff).1 hle'
      have hco :
          (↑(sInf S) : WithTop Real) =
            sInf ((fun μ : Real => (μ : WithTop Real)) '' S) :=
        WithTop.coe_sInf' (s := S) hS_nonempty hS_bdd
      have hlt' : (↑(sInf S) : WithTop Real) < (a : WithTop Real) := by
        have h' :
            sInf ((fun μ : Real => (μ : WithTop Real)) '' S) < (a : WithTop Real) := by
          simpa [infMuInCone, S, T] using h
        simpa [hco] using h'
      have hlt_real : sInf S < a := (WithTop.coe_lt_coe.mp hlt')
      rcases (csInf_lt_iff hS_bdd hS_nonempty).1 hlt_real with ⟨μ, hμS, hμlt⟩
      exact ⟨μ, hμlt, by simpa [S] using hμS⟩

/-- If the constraint system is feasible, the epigraph of the height infimum lies in
the closure of the cone. -/
lemma mem_epigraph_infMuInCone_imp_mem_closure_coneK {n : Nat}
    (Sstar : Set ((Fin n → Real) × Real))
    (hC_ne : intersectionOfHalfspaces (n := n) Sstar ≠ (∅ : Set (Fin n → Real))) :
    epigraph (S := Set.univ) (infMuInConeEReal Sstar) ⊆ closure (coneK Sstar) := by
  classical
  rintro ⟨x, μ⟩ hp
  have hleE : infMuInConeEReal Sstar x ≤ (μ : EReal) :=
    (mem_epigraph_univ_iff (f := infMuInConeEReal Sstar)).1 hp
  have hle_withTop : infMuInCone Sstar x ≤ (μ : WithTop ℝ) := by
    rw [infMuInConeEReal_eq_withTopToEReal] at hleE
    exact WithBot.coe_le_coe.mp hleE
  refine Metric.mem_closure_iff.2 ?_
  intro ε hε
  have hmu_lt :
      (μ : WithTop Real) < ((μ + ε / 2 : Real) : WithTop Real) := by
    exact WithTop.coe_lt_coe.mpr (by linarith)
  have hlt : infMuInCone (n := n) Sstar x < ((μ + ε / 2 : Real) : WithTop Real) :=
    lt_of_le_of_lt hle_withTop hmu_lt
  rcases exists_mu_mem_coneK_lt_of_infMuInCone_lt (n := n) Sstar hC_ne hlt with
    ⟨μ0, hμ0lt, hμ0mem⟩
  set t : Real := μ + ε / 2 - μ0
  have ht_nonneg : 0 ≤ t := by
    have hμ0le : μ0 ≤ μ + ε / 2 := le_of_lt hμ0lt
    dsimp [t]
    linarith
  have hmem_shift :
      (x, μ + ε / 2) ∈ coneK (n := n) Sstar := by
    have hmem := mem_coneK_add_vertical (n := n) (Sstar := Sstar) (xStar := x)
      (μ := μ0) (t := t) hμ0mem ht_nonneg
    have hsum : μ0 + t = μ + ε / 2 := by
      dsimp [t]
      linarith
    simpa [hsum] using hmem
  refine ⟨(x, μ + ε / 2), hmem_shift, ?_⟩
  have hdist : dist (x, μ + ε / 2) (x, μ) = |ε / 2| := by
    calc
      dist (x, μ + ε / 2) (x, μ) = dist (μ + ε / 2) μ := by
        simp
      _ = |(μ + ε / 2) - μ| := Real.dist_eq _ _
      _ = |ε / 2| := by simp [add_sub_cancel_left]
  have hpos : 0 < ε / 2 := by linarith
  have hdist' : dist (x, μ + ε / 2) (x, μ) = (ε / 2 : Real) := by
    calc
      dist (x, μ + ε / 2) (x, μ) = |ε / 2| := hdist
      _ = (ε / 2 : Real) := abs_of_pos hpos
  have hlt : (ε / 2 : Real) < ε := by linarith
  have hdist'' : dist (x, μ) (x, μ + ε / 2) = (ε / 2 : Real) := by
    simpa [dist_comm] using hdist'
  calc
    dist (x, μ) (x, μ + ε / 2) = (ε / 2 : Real) := hdist''
    _ < ε := hlt

/-- If the constraint system is feasible, the cone lies in the epigraph of its height infimum. -/
lemma coneK_subset_epigraph_infMuInCone {n : Nat} (Sstar : Set ((Fin n → Real) × Real))
    (hC_ne : intersectionOfHalfspaces (n := n) Sstar ≠ (∅ : Set (Fin n → Real))) :
    coneK Sstar ⊆ epigraph (S := Set.univ) (infMuInConeEReal Sstar) := by
  classical
  intro p hp
  rcases p with ⟨x, μ⟩
  let C : Set (Fin n → Real) := intersectionOfHalfspaces (n := n) Sstar
  have hCne : C.Nonempty := Set.nonempty_iff_ne_empty.mpr hC_ne
  have hmem :
      (μ : WithTop Real) ∈
        (fun μ : Real => (μ : WithTop Real)) '' {μ : Real | (x, μ) ∈ coneK (n := n) Sstar} := by
    exact ⟨μ, hp, rfl⟩
  have hsubset :
      coneK (n := n) Sstar ⊆
        epigraph (S := (Set.univ : Set (Fin n → Real))) (SupportFunction.coordinate C) := by
    simpa [C] using (coneK_subset_epigraph_coordinateSupport (n := n) Sstar hC_ne)
  have hnotbot :
      SupportFunction.coordinate C x ≠ (⊥ : EReal) :=
    SupportFunction.coordinate_ne_bot_of_nonempty hCne x
  have hnot_top : SupportFunction.coordinate C x ≠ (⊤ : EReal) := by
    have hle0 :
        SupportFunction.coordinate C x ≤ (μ : EReal) := by
      have hmem0 :
          (x, μ) ∈
          epigraph (S := (Set.univ : Set (Fin n → Real))) (SupportFunction.coordinate C) :=
        hsubset hp
      exact (mem_epigraph_univ_iff (f := SupportFunction.coordinate C)).1 hmem0
    intro htop
    have hle : (⊤ : EReal) ≤ (μ : EReal) := by
      have hle' := hle0
      simp [htop] at hle'
    have hμ : (μ : EReal) = ⊤ := (top_le_iff).1 hle
    exact (EReal.coe_ne_top _ hμ).elim
  cases hsf : SupportFunction.coordinate C x with
  | bot =>
      exact (hnotbot hsf).elim
  | top =>
      exact (hnot_top hsf).elim
  | coe a0 =>
      have hbd :
          BddBelow
              ((fun μ : Real => (μ : WithTop Real)) ''
                {μ : Real | (x, μ) ∈ coneK (n := n) Sstar}) := by
        refine ⟨(a0 : WithTop Real), ?_⟩
        intro t ht
        rcases ht with ⟨μ', hμ', rfl⟩
        have hle0 :
            SupportFunction.coordinate C x ≤ (μ' : EReal) := by
          have hmem0 :
              (x, μ') ∈
                epigraph (S := (Set.univ : Set (Fin n → Real))) (SupportFunction.coordinate C) :=
            hsubset hμ'
          exact (mem_epigraph_univ_iff (f := SupportFunction.coordinate C)).1 hmem0
        have hle' : (a0 : EReal) ≤ (μ' : EReal) := by
          simpa [hsf] using hle0
        have hle_real : a0 ≤ μ' := (EReal.coe_le_coe_iff).1 hle'
        exact (WithTop.coe_le_coe.mpr hle_real)
      have hle : infMuInCone (n := n) Sstar x ≤ (μ : WithTop Real) := by
        simpa [infMuInCone] using
          (csInf_le hbd hmem)
      apply (mem_epigraph_univ_iff (f := infMuInConeEReal Sstar)).2
      rw [infMuInConeEReal_eq_withTopToEReal]
      exact WithBot.coe_le_coe.mpr hle

/-- For a feasible constraint system, the closure of the cone lies in the epigraph of the
coordinate support function of the feasible set. -/
lemma closure_coneK_subset_epigraph_coordinateSupport {n : Nat}
    (Sstar : Set ((Fin n → Real) × Real))
    (hC_ne : intersectionOfHalfspaces (n := n) Sstar ≠ (∅ : Set (Fin n → Real))) :
    (let C : Set (Fin n → Real) := intersectionOfHalfspaces (n := n) Sstar
    closure (coneK (n := n) Sstar) ⊆
      epigraph (S := (Set.univ : Set (Fin n → Real))) (SupportFunction.coordinate C)) := by
  classical
  intro C
  have hsubset :
      coneK (n := n) Sstar ⊆
        epigraph (S := (Set.univ : Set (Fin n → Real))) (SupportFunction.coordinate C) := by
    simpa [C] using
      (coneK_subset_epigraph_coordinateSupport (n := n) Sstar hC_ne)
  have hCne : C.Nonempty := Set.nonempty_iff_ne_empty.mpr hC_ne
  have hCconv : Convex ℝ C := convex_intersectionOfHalfspaces (n := n) Sstar
  have hclosed : ERealFunction.ClosedConvexFunction (SupportFunction.coordinate C) :=
    (SupportFunction.coordinate_closedProperConvex_posHom C hCne hCconv).1
  have hclosed_epi :
      IsClosed (epigraph (S := (Set.univ : Set (Fin n → Real))) (SupportFunction.coordinate C)) := by
    exact isClosed_epigraph_univ_of_lowerSemicontinuous (hf := hclosed.2)
  exact closure_minimal hsubset hclosed_epi

/-- If the coordinate constraints are feasible and the epigraph of `g` is the closed
vertical cone, then `g` is the coordinate support function of a nonempty convex set. -/
lemma exists_coordinate_support_of_epigraph_eq_closure_coneK {n : Nat}
    (Sstar : Set ((Fin n → Real) × Real))
    (hC_ne : intersectionOfHalfspaces (n := n) Sstar ≠ (∅ : Set (Fin n → Real)))
    {g : (Fin n → Real) → EReal}
    (hcone :
      epigraph (S := (Set.univ : Set (Fin n → Real))) g =
        closure (coneK (n := n) Sstar)) :
    ∃ D : Set (Fin n → Real), D.Nonempty ∧ Convex ℝ D ∧ g = SupportFunction.coordinate D := by
  have hconv : ConvexFunction g := by
    change Convex ℝ (epigraph Set.univ g)
    rw [hcone]
    exact (convex_coneK Sstar).closure
  have hlsc : LowerSemicontinuous g :=
    (lowerSemicontinuous_iff_closed_sublevel_iff_closed_epigraph g).1.mpr
      ((lowerSemicontinuous_iff_closed_sublevel_iff_closed_epigraph g).2.mpr
        (hcone.symm ▸ isClosed_closure))
  have hne_epi : (epigraph Set.univ g).Nonempty := by
    rw [hcone]
    exact ⟨0, subset_closure (Set.mem_insert _ _)⟩
  obtain ⟨x0, hx0⟩ := Set.nonempty_iff_ne_empty.mpr hC_ne
  have hnotbot : ∀ x, g x ≠ ⊥ := by
    intro x hx
    have hmem : (x, dotProduct x0 x - 1) ∈ epigraph Set.univ g :=
      (mem_epigraph_univ_iff (f := g)).2 (by simp [hx])
    rw [hcone] at hmem
    have hle := (mem_epigraph_univ_iff (f := SupportFunction.coordinate
      (intersectionOfHalfspaces Sstar))).1
      (closure_coneK_subset_epigraph_coordinateSupport Sstar hC_ne hmem)
    have hdot := (SupportFunction.coordinate_le_coe_iff (intersectionOfHalfspaces Sstar)
      x (dotProduct x0 x - 1)).1 hle x0 hx0
    linarith
  have hproper : ProperConvexFunctionOn Set.univ g :=
    ⟨hconv, hne_epi, fun x _ => hnotbot x⟩
  have hcone_epi :
      ∀ t : ℝ, 0 < t →
        (fun p : (Fin n → ℝ) × ℝ => t • p) '' epigraph Set.univ g ⊆ epigraph Set.univ g := by
    intro t ht
    rw [hcone]
    have hsubset : (fun p : (Fin n → ℝ) × ℝ => t • p) '' coneK Sstar ⊆ coneK Sstar := by
      rintro _ ⟨p, hp, rfl⟩
      exact smul_mem_coneK Sstar ht hp
    exact (image_closure_subset_closure_image (continuous_const_smul t)).trans
      (closure_mono hsubset)
  exact (ERealConvex.exists_coordinate_support_iff g).2
    ⟨⟨hconv, hlsc⟩, hproper, posHom_of_epigraph_cone hcone_epi⟩

/-- For a feasible system, the epigraph of its coordinate support function lies in
the epigraph of any function whose epigraph is the closure of its vertical cone. -/
lemma supportEpigraph_subset_of_epigraph_eq_closure_coneK {n : Nat}
    (Sstar : Set ((Fin n → Real) × Real))
    (hC_ne : intersectionOfHalfspaces (n := n) Sstar ≠ (∅ : Set (Fin n → Real)))
    {g : (Fin n → Real) → EReal}
    (hcone :
      epigraph (S := (Set.univ : Set (Fin n → Real))) g =
        closure (coneK (n := n) Sstar)) :
    epigraph (S := (Set.univ : Set (Fin n → Real)))
        (SupportFunction.coordinate (intersectionOfHalfspaces (n := n) Sstar)) ⊆
      epigraph (S := (Set.univ : Set (Fin n → Real))) g := by
  obtain ⟨D, _, _, hgsupp⟩ :=
    exists_coordinate_support_of_epigraph_eq_closure_coneK Sstar hC_ne hcone
  have hSstar : Sstar ⊆ epigraph Set.univ g := by
    intro p hp
    rw [hcone]
    apply subset_closure
    exact Set.mem_insert_of_mem 0 (ConvexCone.subset_hull (Or.inl hp))
  have hDsubset :=
    subset_intersectionOfHalfspaces_of_subset_supportEpigraph Sstar hgsupp hSstar
  rintro ⟨y, μ⟩ hp
  have hleC := (mem_epigraph_univ_iff (f := SupportFunction.coordinate
    (intersectionOfHalfspaces Sstar))).1 hp
  have hdotC := (SupportFunction.coordinate_le_coe_iff (intersectionOfHalfspaces Sstar) y μ).1 hleC
  apply (mem_epigraph_univ_iff (f := g)).2
  rw [hgsupp]
  exact (SupportFunction.coordinate_le_coe_iff D y μ).2 fun x hx => hdotC x (hDsubset hx)

/-- For a feasible system of coordinate inequalities, the real-height epigraph of
the support function of its feasible set equals the epigraph of the convex closure of
the cone height infimum. Both are the closure of the height-infimum epigraph and the
closure of the vertical cone. The height infimum is embedded into `EReal` from `WithTop ℝ`. -/
theorem epigraph_coordinateSupport_eq_closure_chain    {n : Nat} (Sstar : Set ((Fin n → Real) × Real))
    (hC_ne : intersectionOfHalfspaces (n := n) Sstar ≠ (∅ : Set (Fin n → Real))) :
    (let C : Set (Fin n → Real) := intersectionOfHalfspaces (n := n) Sstar
    let f := infMuInConeEReal Sstar
    epigraph (S := (Set.univ : Set (Fin n → Real)))
          (SupportFunction.coordinate C) =
        epigraph (S := (Set.univ : Set (Fin n → Real))) (convexFunctionClosure f) ∧
      epigraph (S := (Set.univ : Set (Fin n → Real))) (convexFunctionClosure f) =
        closure (epigraph (S := (Set.univ : Set (Fin n → Real))) f) ∧
      closure (epigraph (S := (Set.univ : Set (Fin n → Real))) f) =
        closure (coneK (n := n) Sstar)) := by
  dsimp only
  have hclosure := epigraph_convexFunctionClosure_eq_closure_epigraph_of_infMuInCone Sstar
  have hcone : closure (epigraph Set.univ (infMuInConeEReal Sstar)) = closure (coneK Sstar) :=
    Set.Subset.antisymm
      (closure_minimal (mem_epigraph_infMuInCone_imp_mem_closure_coneK Sstar hC_ne) isClosed_closure)
      (closure_mono (coneK_subset_epigraph_infMuInCone Sstar hC_ne))
  have hclosed := hclosure.trans hcone
  refine ⟨Set.Subset.antisymm ?_ ?_, hclosure, hcone⟩
  · exact supportEpigraph_subset_of_epigraph_eq_closure_coneK Sstar hC_ne hclosed
  · rw [hclosed]
    exact closure_coneK_subset_epigraph_coordinateSupport Sstar hC_ne

/-- A half-space containing a nonempty feasible set has its normal-offset pair in the closed vertical cone. -/
lemma halfspace_contains_intersectionOfHalfspaces_imp_mem_closure_coneK {n : Nat}
    (Sstar : Set ((Fin n → Real) × Real))
    (hC_ne : intersectionOfHalfspaces (n := n) Sstar ≠ (∅ : Set (Fin n → Real)))
    (r : HalfspaceRep n) :
    r.set ⊇ intersectionOfHalfspaces (n := n) Sstar →
      (r.xStar, r.muStar) ∈ closure (coneK (n := n) Sstar) := by
  intro hsup
  have hle := (SupportFunction.coordinate_le_coe_iff
    (intersectionOfHalfspaces Sstar) r.xStar r.muStar).2
    ((halfspaceRep_set_superset_iff_forall_dot_le (intersectionOfHalfspaces Sstar) r).1 hsup)
  have hmem := (mem_epigraph_univ_iff
    (f := SupportFunction.coordinate (intersectionOfHalfspaces Sstar))).2 hle
  obtain ⟨h₁, h₂, h₃⟩ := epigraph_coordinateSupport_eq_closure_chain Sstar hC_ne
  exact (h₁.trans (h₂.trans h₃)) ▸ hmem
