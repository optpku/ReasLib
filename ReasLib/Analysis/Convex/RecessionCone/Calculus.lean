/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.RecessionCone.Topology
public import Mathlib.Algebra.Group.Pointwise.Set.Scalar

/-!
# Recession cone calculus

The recession cone of a closed convex set containing zero is the intersection
of all its positive dilations. For a family of closed convex sets with nonempty
intersection, taking the recession cone commutes with intersection. A nonempty
linear preimage of a closed convex set has recession cone given by the same
preimage of the target's recession cone. The module also gives transport rules
for negation and linear equivalences.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Sections 8 and 11.
-/

public section

open scoped Pointwise

section Algebraic

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Elements of the recession cone scale back into `C` from the origin. -/
theorem recessionCone_subset_inv_smul_set {C : Set E}
    (hC0 : (0 : E) ∈ C) :
    ∀ y, y ∈ Set.rayRecessionCone ℝ C → ∀ ε : ℝ, 0 < ε → (ε⁻¹) • y ∈ C := by
  intro y hy ε hε
  simpa using Set.mem_rayRecessionCone_iff.mp hy hC0 ε⁻¹ (inv_nonneg.mpr hε.le)

/-- The inverse-scaling characterization equals the intersection of all positive scalings. -/
theorem inv_smul_set_eq_iInter_smul {C : Set E} :
    { y : E | ∀ ε : ℝ, 0 < ε → (ε⁻¹) • y ∈ C } =
      ⋂ (ε : ℝ) (_ : 0 < ε), (ε • C) := by
  ext y
  constructor
  · intro hy
    have hy' : ∀ ε : ℝ, 0 < ε → y ∈ ε • C := by
      intro ε hε
      have hεne : ε ≠ 0 := ne_of_gt hε
      exact (Set.mem_smul_set_iff_inv_smul_mem₀ hεne C y).2 (hy ε hε)
    simpa using hy'
  · intro hy
    have hy' : ∀ ε : ℝ, 0 < ε → y ∈ ε • C := by
      simpa using hy
    intro ε hε
    have hεne : ε ≠ 0 := ne_of_gt hε
    exact (Set.mem_smul_set_iff_inv_smul_mem₀ hεne C y).1 (hy' ε hε)

/-- Recession directions common to all sets are recession directions of the intersection. -/
theorem iInter_recessionCone_subset {ι : Type*}
    (C : ι → Set E) :
    (⋂ i, Set.rayRecessionCone ℝ (C i)) ⊆ Set.rayRecessionCone ℝ (⋂ i, C i) := by
  intro y hy
  rw [Set.mem_rayRecessionCone_iff]
  intro x hx t ht
  exact Set.mem_iInter.mpr fun i =>
    Set.mem_rayRecessionCone_iff.mp (Set.mem_iInter.mp hy i) (Set.mem_iInter.mp hx i) t ht

/-- Preimage of the recession cone lies in the recession cone of the preimage. -/
theorem preimage_recessionCone_subset_recessionCone_preimage {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F]
    (A : E →ₗ[Real] F)
    {C : Set F} :
    A ⁻¹' (Set.rayRecessionCone ℝ C) ⊆ Set.rayRecessionCone ℝ (A ⁻¹' C) := by
  intro y hy
  rw [Set.mem_rayRecessionCone_iff]
  intro x hx t ht
  change A y ∈ Set.rayRecessionCone ℝ C at hy
  change A x ∈ C at hx
  change A (x + t • y) ∈ C
  simpa only [A.map_add, A.map_smul] using Set.mem_rayRecessionCone_iff.mp hy hx t ht

end Algebraic

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If a closed convex set contains zero and all positive inverse scalings of `y`,
then `y` is a recession direction. -/
theorem inv_smul_set_subset_recessionCone {C : Set E}
    (hCclosed : IsClosed C) (hCconv : Convex ℝ C)
    (hC0 : (0 : E) ∈ C) :
    ∀ y, (∀ ε : ℝ, 0 < ε → (ε⁻¹) • y ∈ C) → y ∈ Set.rayRecessionCone ℝ C := by
  intro y hy
  have hCne : C.Nonempty := ⟨0, hC0⟩
  have hx0 : ∀ t : ℝ, 0 ≤ t → (0 : E) + t • y ∈ C := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      simpa using hC0
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      have hmem : t • y ∈ C := by
        have hmem' := hy (t⁻¹) (inv_pos.mpr htpos)
        simpa using hmem'
      simpa using hmem
  exact halfline_mem_recessionCone (C := C) hCne hCclosed hCconv (x0 := 0) (y := y) hx0

/-- For a closed convex set `C` containing zero, the recession cone is the set of vectors
whose inverse scalings belong to `C` for all positive scalars. This set is the intersection
of all positive dilations of `C`. -/
theorem recessionCone_eq_inv_smul_set_and_iInter {C : Set E} (hCclosed : IsClosed C) (hCconv : Convex ℝ C)
    (hC0 : (0 : E) ∈ C) :
    Set.rayRecessionCone ℝ C =
      { y : E | ∀ ε : ℝ, 0 < ε → (ε⁻¹) • y ∈ C } ∧
      { y : E | ∀ ε : ℝ, 0 < ε → (ε⁻¹) • y ∈ C } =
        ⋂ (ε : ℝ) (_ : 0 < ε), (ε • C) := by
  refine ⟨?_, ?_⟩
  · ext y
    constructor
    · intro hy
      exact recessionCone_subset_inv_smul_set (C := C) hC0 y hy
    · intro hy
      exact inv_smul_set_subset_recessionCone (C := C) hCclosed hCconv hC0 y hy
  · exact inv_smul_set_eq_iInter_smul (C := C)

/-- A recession direction for the intersection yields half-lines in each set. -/
private lemma recessionCone_iInter_halfline {ι : Type*}
    {C : ι → Set E}
    {x0 y : E}
    (hy : y ∈ Set.rayRecessionCone ℝ (⋂ i, C i)) (hx0 : x0 ∈ ⋂ i, C i) :
    ∀ i, ∀ t : ℝ, 0 ≤ t → x0 + t • y ∈ C i := by
  intro i t ht
  exact Set.mem_iInter.mp (Set.mem_rayRecessionCone_iff.mp hy hx0 t ht) i

/-- The recession cone of a nonempty intersection of closed convex sets is contained
in the intersection of their recession cones. -/
theorem recessionCone_iInter_subset {ι : Type*}
    (C : ι → Set E)
    (hCclosed : ∀ i, IsClosed (C i)) (hCconv : ∀ i, Convex Real (C i))
    (hCne : (⋂ i, C i).Nonempty) :
    Set.rayRecessionCone ℝ (⋂ i, C i) ⊆ ⋂ i, Set.rayRecessionCone ℝ (C i) := by
  intro y hy
  rcases hCne with ⟨x0, hx0⟩
  have hx0' : ∀ i, x0 ∈ C i := by
    simpa using hx0
  have hhalf :
      ∀ i, ∀ t : ℝ, 0 ≤ t → x0 + t • y ∈ C i :=
    recessionCone_iInter_halfline (C := C) (x0 := x0) (y := y) hy hx0
  have hyi : ∀ i, y ∈ Set.rayRecessionCone ℝ (C i) := by
    intro i
    have hCne_i : (C i).Nonempty := ⟨x0, hx0' i⟩
    have hx0line : ∀ t : ℝ, 0 ≤ t → x0 + t • y ∈ C i := hhalf i
    exact
      halfline_mem_recessionCone (C := C i) hCne_i (hCclosed i) (hCconv i)
        (x0 := x0) (y := y) hx0line
  simpa using hyi

/-- For an arbitrary family of closed convex sets with a nonempty intersection, the
recession cone of the intersection equals the intersection of the recession cones. -/
theorem recessionCone_iInter_eq_iInter {ι : Type*}
    (C : ι → Set E)
    (hCclosed : ∀ i, IsClosed (C i)) (hCconv : ∀ i, Convex Real (C i))
    (hCne : (⋂ i, C i).Nonempty) :
    Set.rayRecessionCone ℝ (⋂ i, C i) = ⋂ i, Set.rayRecessionCone ℝ (C i) := by
  ext y
  constructor
  · intro hy
    exact (recessionCone_iInter_subset (C := C) hCclosed hCconv hCne) hy
  · intro hy
    exact (iInter_recessionCone_subset (C := C)) hy

/-- Recession cone of a nonempty intersection of two closed convex sets. -/
theorem recessionCone_inter_eq {A B : Set E}
    (hAclosed : IsClosed A) (hBclosed : IsClosed B)
    (hAconv : Convex Real A) (hBconv : Convex Real B)
    (hABne : (A ∩ B).Nonempty) :
    Set.rayRecessionCone ℝ (A ∩ B) = Set.rayRecessionCone ℝ A ∩ Set.rayRecessionCone ℝ B := by
  let C : Bool → Set E := fun b => if b then A else B
  have hCclosed : ∀ b, IsClosed (C b) := by
    intro b
    cases b <;> simp [C, hAclosed, hBclosed]
  have hCconv : ∀ b, Convex Real (C b) := by
    intro b
    cases b <;> simp [C, hAconv, hBconv]
  have hCne : (⋂ b, C b).Nonempty := by
    rcases hABne with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    have hx' : ∀ b, x ∈ C b := by
      intro b
      cases b with
      | false =>
          simpa [C] using hx.2
      | true =>
          simpa [C] using hx.1
    simpa using hx'
  have hInter : (⋂ b, C b) = A ∩ B := by
    ext x
    constructor
    · intro hx
      have hx' : ∀ b, x ∈ C b := by simpa using hx
      have hxA : x ∈ C true := hx' true
      have hxB : x ∈ C false := hx' false
      have hxA' : x ∈ A := by simpa [C] using hxA
      have hxB' : x ∈ B := by simpa [C] using hxB
      exact ⟨hxA', hxB'⟩
    · intro hx
      have hx' : ∀ b, x ∈ C b := by
        intro b
        rcases hx with ⟨hxA, hxB⟩
        cases b with
        | false =>
            simpa [C] using hxB
        | true =>
            simpa [C] using hxA
      simpa using hx'
  have hInterRec :
      (⋂ b, Set.rayRecessionCone ℝ (C b)) =
        Set.rayRecessionCone ℝ A ∩ Set.rayRecessionCone ℝ B := by
    ext x
    constructor
    · intro hx
      have hx' : ∀ b, x ∈ Set.rayRecessionCone ℝ (C b) := by simpa using hx
      have hxA : x ∈ Set.rayRecessionCone ℝ (C true) := hx' true
      have hxB : x ∈ Set.rayRecessionCone ℝ (C false) := hx' false
      have hxA' : x ∈ Set.rayRecessionCone ℝ A := by simpa [C] using hxA
      have hxB' : x ∈ Set.rayRecessionCone ℝ B := by simpa [C] using hxB
      exact ⟨hxA', hxB'⟩
    · intro hx
      have hx' : ∀ b, x ∈ Set.rayRecessionCone ℝ (C b) := by
        intro b
        rcases hx with ⟨hxA, hxB⟩
        cases b with
        | false =>
            simpa [C] using hxB
        | true =>
            simpa [C] using hxA
      simpa using hx'
  calc
    Set.rayRecessionCone ℝ (A ∩ B) = Set.rayRecessionCone ℝ (⋂ b, C b) := by
      simp [hInter]
    _ = ⋂ b, Set.rayRecessionCone ℝ (C b) := by
      exact recessionCone_iInter_eq_iInter (C := C) hCclosed hCconv hCne
    _ = Set.rayRecessionCone ℝ A ∩ Set.rayRecessionCone ℝ B := by
      simp [hInterRec]

end Normed

/-- If the preimage of a closed convex set under a linear map is nonempty, every recession
direction of the preimage maps to a recession direction of the set. -/
theorem recessionCone_preimage_linearMap_subset {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →ₗ[Real] F)
    {C : Set F} (hCclosed : IsClosed C) (hCconv : Convex ℝ C)
    (hCne : (A ⁻¹' C).Nonempty) :
    Set.rayRecessionCone ℝ (A ⁻¹' C) ⊆ A ⁻¹' (Set.rayRecessionCone ℝ C) := by
  intro y hy
  have htarget : C.Nonempty := Set.nonempty_of_nonempty_preimage hCne
  rcases hCne with ⟨x0, hx0⟩
  change A y ∈ Set.rayRecessionCone ℝ C
  apply halfline_mem_recessionCone htarget hCclosed hCconv (x0 := A x0)
  intro t ht
  have hpre := Set.mem_rayRecessionCone_iff.mp hy hx0 t ht
  change A (x0 + t • y) ∈ C at hpre
  simpa only [A.map_add, A.map_smul] using hpre

/-- The recession cone of a nonempty linear preimage of a closed convex set is the
linear preimage of the recession cone of the set. -/
theorem recessionCone_preimage_linearMap {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →ₗ[Real] F)
    {C : Set F} (hCclosed : IsClosed C) (hCconv : Convex ℝ C)
    (hCne : (A ⁻¹' C).Nonempty) :
    Set.rayRecessionCone ℝ (A ⁻¹' C) = A ⁻¹' (Set.rayRecessionCone ℝ C) := by
  exact Set.Subset.antisymm (recessionCone_preimage_linearMap_subset A hCclosed hCconv hCne)
    (preimage_recessionCone_subset_recessionCone_preimage A)

/-- Recession directions of a negated set are the negations of recession directions. -/
lemma recessionCone_neg_set_iff {E : Type*} [AddCommGroup E] [Module Real E] (C : Set E) (y : E) :
    y ∈ Set.rayRecessionCone ℝ (-C) ↔ (-y) ∈ Set.rayRecessionCone ℝ C := by
  simp only [Set.mem_rayRecessionCone_iff (R := ℝ)]
  constructor
  · intro hy x hx t ht
    have hx' : (-x) ∈ (-C) := by simpa using hx
    have hmem : (-x) + t • y ∈ (-C) := hy hx' t ht
    -- `-( (-x) + t•y ) = x + t•(-y)`.
    have : -((-x) + t • y) ∈ C := by simpa using hmem
    simpa [neg_add, add_assoc, add_left_comm, add_comm, smul_neg] using this
  · intro hy x hx t ht
    have hx' : (-x) ∈ C := by simpa using hx
    have hmem : (-x) + t • (-y) ∈ C := hy hx' t ht
    -- Membership in `-C` is preimage under negation.
    have hmem' : (-x) + (-(t • y)) ∈ C := by
      simpa [smul_neg] using hmem
    have : -(x + t • y) ∈ C := by
      -- Rewrite the goal into the form provided by `hmem'`.
      rw [neg_add]
      exact hmem'
    simpa using this

/-- Membership in a recession cone is preserved under preimages by linear equivalences. -/
lemma mem_recessionCone_preimage_linearEquiv_iff
    {E F : Type*} [AddCommGroup E] [Module Real E] [AddCommGroup F] [Module Real F]
    (φ : E ≃ₗ[Real] F) (C : Set F) (y : E) :
    y ∈ Set.rayRecessionCone ℝ (φ ⁻¹' C) ↔ φ y ∈ Set.rayRecessionCone ℝ C := by
  simp only [Set.mem_rayRecessionCone_iff (R := ℝ)]
  constructor
  · intro hy x hx t ht
    have hxE : φ.symm x ∈ φ ⁻¹' C := by simpa using hx
    have hmem : φ.symm x + t • y ∈ φ ⁻¹' C := hy hxE t ht
    have : φ (φ.symm x + t • y) ∈ C := hmem
    simpa [φ.map_add, φ.map_smul] using this
  · intro hy x hx t ht
    have hx' : φ x ∈ C := hx
    have : φ x + t • φ y ∈ C := hy hx' t ht
    have : φ (x + t • y) ∈ C := by simpa [φ.map_add, φ.map_smul] using this
    exact this
