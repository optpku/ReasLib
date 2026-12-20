/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.SimpleExtension.SaddlePoint

/-!
# Admissible extensions of saddle functions

An admissible concave-convex extension agrees with the real kernel on
the constraint product and takes the prescribed infinite values where
exactly one coordinate lies outside its constraint set. These
conditions place it in the pointwise interval between the lower and
upper simple extensions. For continuous concave-convex data on a
product of nonempty closed convex sets, the lower extension is the
least admissible member, has nonempty effective domain, and is fixed
by both partial closures.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 34.
-/

@[expose] public noncomputable section

namespace Bifunction

variable {m n : ℕ}

/-- A concave-convex saddle-function is an admissible extension of `J` from `C × D` when it
agrees with `J` on `C × D`, takes the upper-simple-extension value `⊤` on `C × Dᶜ`, and takes
the lower-simple-extension value `⊥` on `Cᶜ × D`. -/
def IsAdmissibleExtension
    (C : Set (Fin m → ℝ)) (D : Set (Fin n → ℝ))
    (J : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (L : ((Fin m → ℝ) → (Fin n → ℝ) → EReal)) : Prop :=
  IsConcaveConvexOn Set.univ Set.univ L ∧
    (∀ u ∈ C, ∀ v ∈ D, L u v = ((J u v : ℝ) : EReal)) ∧
    (∀ u ∈ C, ∀ v ∉ D, L u v = (⊤ : EReal)) ∧
    ∀ u ∉ C, ∀ v ∈ D, L u v = (⊥ : EReal)

/-- The class of all admissible concave-convex extensions of `J` from `C × D` to
`ℝ^m × ℝ^n`. -/
def admissibleExtensions
    (C : Set (Fin m → ℝ)) (D : Set (Fin n → ℝ))
    (J : (Fin m → ℝ) → (Fin n → ℝ) → ℝ) : Set (((Fin m → ℝ) → (Fin n → ℝ) → EReal)) :=
  {L | IsAdmissibleExtension C D J L}

/-- An admissible extension lies pointwise above the lower simple extension. -/
lemma IsAdmissibleExtension.lower_le
    {C : Set (Fin m → ℝ)} {D : Set (Fin n → ℝ)}
    {J : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {L : ((Fin m → ℝ) → (Fin n → ℝ) → EReal)}
    (hL : IsAdmissibleExtension C D J L) :
    let JE : ((Fin m → ℝ) → (Fin n → ℝ) → EReal) := fun u v => ((J u v : ℝ) : EReal)
    lowerSimpleExtension C D JE ≤ L := by
  intro JE u v
  rcases hL with ⟨_hcc, hOn, hTop, _hBot⟩
  by_cases hu : u ∈ C
  · by_cases hv : v ∈ D
    · simpa [JE, lowerSimpleExtension, hu, hv] using le_of_eq (hOn u hu v hv).symm
    · simpa [JE, lowerSimpleExtension, hu, hv] using le_of_eq (hTop u hu v hv).symm
  · simp [lowerSimpleExtension, hu]

/-- An admissible extension lies pointwise below the upper simple extension. -/
lemma IsAdmissibleExtension.le_upper
    {C : Set (Fin m → ℝ)} {D : Set (Fin n → ℝ)}
    {J : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {L : ((Fin m → ℝ) → (Fin n → ℝ) → EReal)}
    (hL : IsAdmissibleExtension C D J L) :
    let JE : ((Fin m → ℝ) → (Fin n → ℝ) → EReal) := fun u v => ((J u v : ℝ) : EReal)
    L ≤ upperSimpleExtension C D JE := by
  intro JE u v
  rcases hL with ⟨_hcc, hOn, _hTop, hBot⟩
  by_cases hv : v ∈ D
  · by_cases hu : u ∈ C
    · simpa [JE, upperSimpleExtension, hu, hv] using le_of_eq (hOn u hu v hv)
    · simpa [JE, upperSimpleExtension, hu, hv] using le_of_eq (hBot u hu v hv)
  · simp [upperSimpleExtension, hv]

/-- The admissible-extension side conditions are equivalent to lying between the lower and upper
simple extensions of the `EReal`-valued kernel associated to `J`. -/
lemma isAdmissibleExtension_iff_between
    {C : Set (Fin m → ℝ)} {D : Set (Fin n → ℝ)}
    {J : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {L : ((Fin m → ℝ) → (Fin n → ℝ) → EReal)} :
    IsAdmissibleExtension C D J L ↔
      let JE : ((Fin m → ℝ) → (Fin n → ℝ) → EReal) := fun u v => ((J u v : ℝ) : EReal)
      IsConcaveConvexOn Set.univ Set.univ L ∧
        lowerSimpleExtension C D JE ≤ L ∧
        L ≤ upperSimpleExtension C D JE := by
  constructor
  · intro hL
    refine ⟨hL.1, ?_, ?_⟩
    · exact IsAdmissibleExtension.lower_le hL
    · exact IsAdmissibleExtension.le_upper hL
  · intro hL
    rcases hL with ⟨hcc, hLower, hUpper⟩
    refine ⟨hcc, ?_, ?_, ?_⟩
    · intro u hu v hv
      have hLe : ((J u v : ℝ) : EReal) ≤ L u v := by
        simpa [lowerSimpleExtension, hu, hv] using hLower u v
      have hGe : L u v ≤ ((J u v : ℝ) : EReal) := by
        simpa [upperSimpleExtension, hu, hv] using hUpper u v
      exact le_antisymm hGe hLe
    · intro u hu v hv
      have hTopLe : (⊤ : EReal) ≤ L u v := by
        simpa [lowerSimpleExtension, hu, hv] using hLower u v
      exact top_le_iff.mp hTopLe
    · intro u hu v hv
      have hLeBot : L u v ≤ (⊥ : EReal) := by
        simpa [upperSimpleExtension, hu, hv] using hUpper u v
      exact le_bot_iff.mp hLeBot

/-- The admissible-extension class is exactly the interval between the lower and upper simple
extensions inside the concave-convex functions. -/
lemma admissibleExtensions_eq_interval
    {C : Set (Fin m → ℝ)} {D : Set (Fin n → ℝ)}
    (J : (Fin m → ℝ) → (Fin n → ℝ) → ℝ) :
    let JE : ((Fin m → ℝ) → (Fin n → ℝ) → EReal) := fun u v => ((J u v : ℝ) : EReal)
    admissibleExtensions C D J =
      {L | IsConcaveConvexOn Set.univ Set.univ L ∧
          lowerSimpleExtension C D JE ≤ L ∧
          L ≤ upperSimpleExtension C D JE} := by
  intro JE
  ext L
  change IsAdmissibleExtension C D J L ↔
    (IsConcaveConvexOn Set.univ Set.univ L ∧
      lowerSimpleExtension C D JE ≤ L ∧
      L ≤ upperSimpleExtension C D JE)
  exact isAdmissibleExtension_iff_between

-- Proof sketch: rewrite the admissible class as the interval between the lower and upper simple
-- extensions, then keep only the part of Corollary 34.2.4 that survives the corrected Section 34
-- pipeline. In the present formalization, the full "closed equivalence class" package is too
-- strong: what is stable is that the lower simple extension is itself an admissible closed proper
-- representative, is the least admissible member, and every admissible member stays below the
-- upper simple extension.

/-- The lower extension is least among admissible extensions of continuous finite concave-convex
data. It has nonempty effective domain and is fixed by both partial closures. -/
theorem lowerExtension_least_closed {C : Set (Fin m → ℝ)} {D : Set (Fin n → ℝ)}
    (hCclosed : IsClosed C) (hDclosed : IsClosed D) (hCconv : Convex ℝ C)
    (hDconv : Convex ℝ D) (hCne : C.Nonempty) (hDne : D.Nonempty)
    {J : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    (hcont : ContinuousOn (fun p => J p.1 p.2) (C ×ˢ D))
    (hcc : IsConcaveConvexOn C D (erealOfRealBifunction J)) :
    let K := lowerSimpleExtensionOfReal C D J
    let Ω := admissibleExtensions C D J
    IsLeast Ω K ∧ (∀ L ∈ Ω, L ≤ upperSimpleExtensionOfReal C D J) ∧
      ({u | ∀ v, (⊥ : EReal) < K u v} ×ˢ {v | ∀ u, K u v < ⊤}).Nonempty ∧
      concaveClosureInFirst K = K ∧ convexClosureInSecond K = K := by
  intro K Ω
  obtain ⟨hshape, hfirst, hsecond, hproper⟩ :=
    lowerExtension_closed_proper hCne hDne hCclosed hDclosed hCconv hDconv hcont hcc
  have hmem : K ∈ Ω := isAdmissibleExtension_iff_between.mpr
    ⟨hshape, le_rfl, lowerSimpleExtension_le_upperSimpleExtension⟩
  exact ⟨⟨hmem, fun _ h => IsAdmissibleExtension.lower_le h⟩,
    fun _ h => IsAdmissibleExtension.le_upper h, hproper, hfirst, hsecond⟩

end Bifunction
