/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Suwan Wu, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.HyperplaneSeparation
public import ReasLib.Analysis.Convex.Cone.Bounded
public import ReasLib.Analysis.Convex.Cone.Closure
public import ReasLib.Analysis.InnerProductSpace.Halfspace

/-! # Homogeneous hyperplane separation for convex cones -/

public section

open scoped Matrix

/-- If two nonempty sets are properly separated and one is closed under positive scaling,
they admit a proper separating hyperplane through the origin. -/
theorem exists_properSeparation_through_origin_of_isConeSet (n : Nat)
    (C₁ C₂ : Set (Fin n → Real)) (hC₁ne : C₁.Nonempty) (hC₂ne : C₂.Nonempty)
    (hcone : IsConeSet n C₁ ∨ IsConeSet n C₂) :
    (∃ H, HyperplaneSeparatesProperly n H C₁ C₂) →
      ∃ H, HyperplaneSeparatesProperly n H C₁ C₂ ∧ (0 : Fin n → Real) ∈ H := by
  classical
  intro hexists
  have aux (C₁ C₂ : Set (Fin n → Real)) (hC₁ne : C₁.Nonempty) (hC₂ne : C₂.Nonempty)
      (hC₂cone : IsConeSet n C₂) :
      (∃ H, HyperplaneSeparatesProperly n H C₁ C₂) →
        ∃ H, HyperplaneSeparatesProperly n H C₁ C₂ ∧ (0 : Fin n → Real) ∈ H := by
    intro hexists
    rcases hexists with ⟨H₀, hsep₀⟩
    rcases hyperplaneSeparatesProperly_oriented n H₀ C₁ C₂ hsep₀ with
      ⟨b, β, hb0, hH₀, hC₁β, hC₂β, hnot₀⟩
    let S : Set Real := (fun x : Fin n → Real => x ⬝ᵥ b) '' C₂
    have hBdd : BddAbove S :=
      bddAbove_image_dotProduct_of_forall_le (n := n) (C := C₂) b β (fun x hx => hC₂β x hx)
    let β' : Real := sSup S
    let H : Set (Fin n → Real) := {x : Fin n → Real | x ⬝ᵥ b = β'}
    have hSnonempty : S.Nonempty := Set.image_nonempty.2 hC₂ne
    have hβ'leβ : β' ≤ β := by
      refine csSup_le hSnonempty ?_
      intro y hy
      rcases hy with ⟨x, hx, rfl⟩
      exact hC₂β x hx
    have hC₂β' : ∀ x ∈ C₂, x ⬝ᵥ b ≤ β' := by
      intro x hx
      have : x ⬝ᵥ b ≤ sSup S := by
        refine le_csSup hBdd ?_
        exact ⟨x, hx, rfl⟩
      simpa [β', S] using this
    have hC₁β' : ∀ x ∈ C₁, β' ≤ x ⬝ᵥ b := by
      intro x hx
      exact le_trans hβ'leβ (hC₁β x hx)
    have hsep : HyperplaneSeparatesProperly n H C₁ C₂ := by
      refine ⟨?_, ?_⟩
      · refine ⟨hC₁ne, hC₂ne, b, β', hb0, rfl, ?_⟩
        refine Or.inr ?_
        refine ⟨?_, ?_⟩
        · intro x hx
          exact hC₂β' x hx
        · intro x hx
          exact hC₁β' x hx
      · -- Properness: either `β' = β` and we reuse `hnot₀`, or `β' < β` and then `C₁ ⊄ H`.
        rcases lt_or_eq_of_le hβ'leβ with hlt | heq
        · rcases hC₁ne with ⟨x0, hx0⟩
          have hx0gt : β' < x0 ⬝ᵥ b := lt_of_lt_of_le hlt (hC₁β x0 hx0)
          have hx0not : x0 ∉ H := by
            simp [H, ne_of_gt hx0gt]
          intro hboth
          exact hx0not (hboth.1 hx0)
        · have hHeq : H = H₀ := by
            simpa [H, heq] using hH₀.symm
          simpa [hHeq] using hnot₀
    have hβ'zero : β' = 0 := by
      simpa [β', S] using
        IsConeSet.sSup_image_dotProduct_eq_zero (n := n) (C := C₂) hC₂ne hC₂cone b
          (by simpa [S] using hBdd)
    have h0mem : (0 : Fin n → Real) ∈ H := by
      simp [H, hβ'zero]
    exact ⟨H, hsep, h0mem⟩
  cases hcone with
  | inr hC₂cone =>
      exact aux C₁ C₂ hC₁ne hC₂ne hC₂cone hexists
  | inl hC₁cone =>
      -- Swap the sets so the cone is on the right, then swap back.
      rcases hexists with ⟨H, hsep⟩
      have hsep' : HyperplaneSeparatesProperly n H C₂ C₁ :=
        HyperplaneSeparatesProperly.symm (n := n) (H := H) (C₁ := C₁) (C₂ := C₂) hsep
      rcases aux C₂ C₁ hC₂ne hC₁ne hC₁cone ⟨H, hsep'⟩ with ⟨H', hsep'', h0H'⟩
      refine ⟨H', ?_, h0H'⟩
      exact HyperplaneSeparatesProperly.symm (n := n) (H := H') (C₁ := C₂) (C₂ := C₁) hsep''

/-- If `a ∉ K` for a nonempty closed convex cone `K`, then some homogeneous closed half-space
contains `K` but excludes `a`. -/
lemma exists_homogeneous_halfspace_excluding_of_notMem {n : Nat}
    {K : Set (Fin n → Real)} (hKne : K.Nonempty) (hKclosed : IsClosed K) (hK : IsConvexCone n K)
    {a : Fin n → Real} (ha : a ∉ K) :
    ∃ b : Fin n → Real, b ≠ 0 ∧ K ⊆ {x : Fin n → Real | x ⬝ᵥ b ≤ 0} ∧ 0 < a ⬝ᵥ b := by
  classical
  rcases
      exists_strict_dotProduct_separator_of_notMem (n := n) (K := K) hKne hKclosed
        hK.2 ha with
    ⟨b, β, hb0, hKleβ, hβlt⟩
  have hbdd : BddAbove ((fun x : Fin n → Real => x ⬝ᵥ b) '' K) :=
    bddAbove_image_dotProduct_of_forall_le (n := n) (C := K) b β (fun x hx => hKleβ x hx)
  have hKle0 : ∀ x ∈ K, x ⬝ᵥ b ≤ 0 :=
    IsConeSet.dotProduct_le_zero_of_bddAbove (n := n) (C := K) hK.1 (b := b) hbdd
  have h0leβ : 0 ≤ β := by
    have hSnonempty : ((fun x : Fin n → Real => x ⬝ᵥ b) '' K).Nonempty :=
      Set.image_nonempty.2 hKne
    have hsSup :
        sSup ((fun x : Fin n → Real => x ⬝ᵥ b) '' K) = (0 : Real) :=
      IsConeSet.sSup_image_dotProduct_eq_zero (n := n) (C := K) hKne hK.1 b hbdd
    have : sSup ((fun x : Fin n → Real => x ⬝ᵥ b) '' K) ≤ β := by
      refine csSup_le hSnonempty ?_
      intro y hy
      rcases hy with ⟨x, hxK, rfl⟩
      exact hKleβ x hxK
    simpa [hsSup] using this
  have ha_pos : 0 < a ⬝ᵥ b := lt_of_le_of_lt h0leβ hβlt
  refine ⟨b, hb0, ?_, ha_pos⟩
  intro x hxK
  exact hKle0 x hxK

/-- The intersection of the homogeneous closed half-spaces with nonzero normal containing
a nonempty closed convex cone is the cone itself. -/
theorem iInter_homogeneous_halfspaces_eq_of_isClosed_convexCone (n : Nat)
    (K : Set (Fin n → Real)) (hKne : K.Nonempty) (hKclosed : IsClosed K) (hK : IsConvexCone n K) :
    (⋂ (b : Fin n → Real) (_hb : b ≠ 0)
        (_hKb : K ⊆ {x : Fin n → Real | x ⬝ᵥ b ≤ 0}), {x : Fin n → Real | x ⬝ᵥ b ≤ 0}) = K := by
  classical
  ext a
  constructor
  · intro ha
    by_contra haK
    rcases
        exists_homogeneous_halfspace_excluding_of_notMem (n := n) (K := K)
          hKne hKclosed hK (a := a) haK with
      ⟨b, hb0, hKb, ha_pos⟩
    have ha_mem : a ∈ {x : Fin n → Real | x ⬝ᵥ b ≤ 0} := by
      have h1 :
          a ∈
            ⋂ (_hb : b ≠ 0) (_hKb : K ⊆ {x : Fin n → Real | x ⬝ᵥ b ≤ 0}),
              {x : Fin n → Real | x ⬝ᵥ b ≤ 0} :=
        (Set.mem_iInter.1 ha) b
      have h2 :
          a ∈
            ⋂ (_hKb : K ⊆ {x : Fin n → Real | x ⬝ᵥ b ≤ 0}),
              {x : Fin n → Real | x ⬝ᵥ b ≤ 0} :=
        (Set.mem_iInter.1 h1) hb0
      exact (Set.mem_iInter.1 h2) hKb
    have ha_le : a ⬝ᵥ b ≤ 0 := by simpa using ha_mem
    exact (not_lt_of_ge ha_le) ha_pos
  · intro haK
    refine Set.mem_iInter.2 ?_
    intro b
    refine Set.mem_iInter.2 ?_
    intro hb
    refine Set.mem_iInter.2 ?_
    intro hKb
    exact hKb haK

/-- If a homogeneous closed half-space `{x | x ⬝ᵥ b ≤ 0}` contains `S`, then it contains the
closure of the convex cone hull of `S`. -/
lemma closure_convexConeHull_subset_dotProduct_le_zero {n : Nat} (S : Set (Fin n → Real))
    (b : Fin n → Real) (hSb : S ⊆ {x : Fin n → Real | x ⬝ᵥ b ≤ 0}) :
    closure (ConvexCone.hull Real S : Set (Fin n → Real)) ⊆ {x : Fin n → Real | x ⬝ᵥ b ≤ 0} := by
  have hhull : ConvexCone.hull Real S ≤ dotProductNonposCone b :=
    ConvexCone.hull_min (C := dotProductNonposCone b) hSb
  exact closure_minimal hhull (isClosed_setOf_dotProduct_le b 0)

/-- For `K = closure (ConvexCone.hull ℝ S)`, intersecting all homogeneous closed half-spaces
containing `S` is the same as intersecting those containing `K`. -/
private lemma iInter_homogeneous_halfspaces_eq_closed_coneHull (n : Nat) (S : Set (Fin n → Real)) :
    (⋂ (b : Fin n → Real) (_hb : b ≠ 0)
        (_hSb : S ⊆ {x : Fin n → Real | x ⬝ᵥ b ≤ 0}), {x : Fin n → Real | x ⬝ᵥ b ≤ 0}) =
      ⋂ (b : Fin n → Real) (_hb : b ≠ 0)
        (_hKb : closure (ConvexCone.hull Real S : Set (Fin n → Real)) ⊆
            {x : Fin n → Real | x ⬝ᵥ b ≤ 0}),
          {x : Fin n → Real | x ⬝ᵥ b ≤ 0} := by
  classical
  set K : Set (Fin n → Real) := closure (ConvexCone.hull Real S : Set (Fin n → Real))
  have hSK : S ⊆ K := by
    intro x hxS
    exact subset_closure (ConvexCone.subset_hull (R := Real) (s := S) hxS)
  ext x
  constructor
  · intro hx
    refine Set.mem_iInter.2 ?_
    intro b
    refine Set.mem_iInter.2 ?_
    intro hb
    refine Set.mem_iInter.2 ?_
    intro hKb
    have hx' :
        x ∈
          ⋂ (_hSb : S ⊆ {x : Fin n → Real | x ⬝ᵥ b ≤ 0}),
            {x : Fin n → Real | x ⬝ᵥ b ≤ 0} :=
      (Set.mem_iInter.1 ((Set.mem_iInter.1 hx) b) hb)
    have hSb : S ⊆ {x : Fin n → Real | x ⬝ᵥ b ≤ 0} := fun y hyS => hKb (hSK hyS)
    exact (Set.mem_iInter.1 hx') hSb
  · intro hx
    refine Set.mem_iInter.2 ?_
    intro b
    refine Set.mem_iInter.2 ?_
    intro hb
    refine Set.mem_iInter.2 ?_
    intro hSb
    have hKb :
        K ⊆ {x : Fin n → Real | x ⬝ᵥ b ≤ 0} := by
      have : closure (ConvexCone.hull Real S : Set (Fin n → Real)) ⊆
          {x : Fin n → Real | x ⬝ᵥ b ≤ 0} :=
        closure_convexConeHull_subset_dotProduct_le_zero (n := n) S b hSb
      simpa [K] using this
    have hx' :
        x ∈
          ⋂ (_hKb : K ⊆ {x : Fin n → Real | x ⬝ᵥ b ≤ 0}),
            {x : Fin n → Real | x ⬝ᵥ b ≤ 0} :=
      (Set.mem_iInter.1 ((Set.mem_iInter.1 hx) b) hb)
    exact (Set.mem_iInter.1 hx') hKb

/-- The closure of the convex cone hull of a nonempty set equals the intersection of the
homogeneous closed half-spaces with nonzero normal containing the set. -/
theorem closure_convexConeHull_eq_iInter_homogeneous_halfspaces (n : Nat)
    (S : Set (Fin n → Real)) (hSne : S.Nonempty) :
    closure (ConvexCone.hull Real S : Set (Fin n → Real)) =
      ⋂ (b : Fin n → Real) (_hb : b ≠ 0)
        (_hSb : S ⊆ {x : Fin n → Real | x ⬝ᵥ b ≤ 0}), {x : Fin n → Real | x ⬝ᵥ b ≤ 0} := by
  classical
  set K : Set (Fin n → Real) := closure (ConvexCone.hull Real S : Set (Fin n → Real))
  have hKne : K.Nonempty := by
    rcases hSne with ⟨x, hxS⟩
    refine ⟨x, ?_⟩
    refine subset_closure ?_
    exact ConvexCone.subset_hull (R := Real) (s := S) hxS
  have hKclosed : IsClosed K := by
    simp [K]
  have hKcone : IsConvexCone n K := by
    have hconeHull : IsConeSet n (ConvexCone.hull Real S : Set (Fin n → Real)) := by
      intro x hx t ht
      exact (ConvexCone.hull Real S).smul_mem ht hx
    have hconeK : IsConeSet n K := by
      simpa [K] using (IsConeSet.closure (n := n) (K := (ConvexCone.hull Real S :
        Set (Fin n → Real))) hconeHull)
    have hconvHull : Convex Real (ConvexCone.hull Real S : Set (Fin n → Real)) :=
      (ConvexCone.hull Real S).convex
    have hconvK : Convex Real K := by
      simpa [K] using hconvHull.closure
    exact ⟨hconeK, hconvK⟩
  have hcor71 :
      (⋂ (b : Fin n → Real) (_hb : b ≠ 0)
          (_hKb : K ⊆ {x : Fin n → Real | x ⬝ᵥ b ≤ 0}),
        {x : Fin n → Real | x ⬝ᵥ b ≤ 0}) = K :=
    iInter_homogeneous_halfspaces_eq_of_isClosed_convexCone (n := n) (K := K) hKne hKclosed hKcone
  have hswap :
      (⋂ (b : Fin n → Real) (_hb : b ≠ 0)
          (_hSb : S ⊆ {x : Fin n → Real | x ⬝ᵥ b ≤ 0}),
        {x : Fin n → Real | x ⬝ᵥ b ≤ 0}) =
        ⋂ (b : Fin n → Real) (_hb : b ≠ 0)
          (_hKb : K ⊆ {x : Fin n → Real | x ⬝ᵥ b ≤ 0}),
            {x : Fin n → Real | x ⬝ᵥ b ≤ 0} := by
    simpa [K] using (iInter_homogeneous_halfspaces_eq_closed_coneHull (n := n) S)
  calc
    closure (ConvexCone.hull Real S : Set (Fin n → Real)) = K := by simp [K]
    _ = ⋂ (b : Fin n → Real) (_hb : b ≠ 0)
          (_hKb : K ⊆ {x : Fin n → Real | x ⬝ᵥ b ≤ 0}),
            {x : Fin n → Real | x ⬝ᵥ b ≤ 0} := by
          simpa using hcor71.symm
    _ = ⋂ (b : Fin n → Real) (_hb : b ≠ 0)
          (_hSb : S ⊆ {x : Fin n → Real | x ⬝ᵥ b ≤ 0}),
            {x : Fin n → Real | x ⬝ᵥ b ≤ 0} := by
          simpa using hswap.symm

/-- In positive dimension, there exists a nonzero vector in `ℝ^n` (as functions `Fin n → ℝ`). -/
private lemma exists_nonzero_coordinate_vector {n : Nat} (hn : 0 < n) :
    ∃ b : Fin n → Real, b ≠ 0 := by
  let i : Fin n := ⟨0, hn⟩
  refine ⟨Pi.single i 1, ?_⟩
  intro h
  have h10 : (1 : ℝ) = 0 := by
    simpa using congrFun h i
  exact one_ne_zero h10

/-- If `K = ∅` in positive dimension, then `K` lies in a homogeneous closed half-space
`{x | x ⬝ᵥ b ≤ 0}` with `b ≠ 0`. -/
private lemma exists_homogeneous_halfspace_of_eq_empty {n : Nat} (hn : 0 < n) (K : Set (Fin n → Real))
    (hKempty : K = ∅) :
    ∃ b : Fin n → Real, b ≠ 0 ∧ K ⊆ {x : Fin n → Real | x ⬝ᵥ b ≤ 0} := by
  rcases exists_nonzero_coordinate_vector (n := n) hn with ⟨b, hb0⟩
  refine ⟨b, hb0, ?_⟩
  simp [hKempty]

/-- From a proper separating hyperplane through the origin between `{a}` and `K`, extract a
nonzero normal `b` for a homogeneous closed half-space containing `K`. -/
private lemma exists_homogeneous_halfspace_of_properSeparation {n : Nat}
    {K : Set (Fin n → Real)} {a : Fin n → Real} {H : Set (Fin n → Real)}
    (hsep : HyperplaneSeparatesProperly n H ({a} : Set (Fin n → Real)) K)
    (h0 : (0 : Fin n → Real) ∈ H) :
    ∃ b : Fin n → Real, b ≠ 0 ∧ K ⊆ {x : Fin n → Real | x ⬝ᵥ b ≤ 0} := by
  classical
  rcases hyperplaneSeparatesProperly_oriented n H ({a} : Set (Fin n → Real)) K hsep with
    ⟨b, β, hb0, hHdef, _ha, hKle, _hproper⟩
  have hβ0 : β = 0 := by
    have : (0 : Real) = β := by
      simpa [hHdef] using h0
    simpa using this.symm
  refine ⟨b, hb0, ?_⟩
  intro x hxK
  have hxle : x ⬝ᵥ b ≤ β := hKle x hxK
  simpa [hβ0] using hxle

/-- In positive dimension, a convex cone other than the whole space is contained in a
homogeneous closed half-space with nonzero normal. -/
theorem IsConvexCone.exists_subset_homogeneous_halfspace_of_ne_univ (n : Nat) (hn : 0 < n)
    (K : Set (Fin n → Real)) (hK : IsConvexCone n K) (hKne : K ≠ Set.univ) :
    ∃ b : Fin n → Real, b ≠ 0 ∧ K ⊆ {x : Fin n → Real | x ⬝ᵥ b ≤ 0} := by
  classical
  by_cases hKempty : K = ∅
  ·
    exact exists_homogeneous_halfspace_of_eq_empty (n := n) hn K hKempty
  ·
    have hKne' : K.Nonempty := Set.nonempty_iff_ne_empty.2 hKempty
    rcases ((Set.ne_univ_iff_exists_notMem (s := K)).1 hKne) with ⟨a, haK⟩
    rcases
        cor11_5_2_exists_hyperplaneSeparatesProperly_point (n := n) (C := K) (a := a) hKne'
          hK.2 haK with
      ⟨H₀, hsep₀⟩
    rcases
        exists_properSeparation_through_origin_of_isConeSet (n := n)
          ({a} : Set (Fin n → Real)) K (Set.singleton_nonempty a) hKne' (Or.inr hK.1)
          ⟨H₀, hsep₀⟩ with
      ⟨H, hsep, h0H⟩
    exact
      exists_homogeneous_halfspace_of_properSeparation (n := n) (K := K) (a := a)
        (H := H) hsep h0H
