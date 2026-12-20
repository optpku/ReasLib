/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Module.Pi
public import ReasLib.Data.EReal.Function

/-!
# Sectionwise convexity and concavity

Jensen convexity and concavity for extended-real-valued functions on a
set compare convex combinations that remain in the set. A
concave-convex bifunction has concave first-variable sections and
convex second-variable sections. A convex-concave bifunction reverses
those inequalities. When both conditions hold on the whole spaces,
every section in either coordinate satisfies both Jensen inequalities.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 33.
-/

@[expose] public section

/-- Convex Jensen inequality for two points of `C` whose weighted combination belongs to `C`. -/
def ERealFunction.IsJensenConvexOn {X : Type*} [AddCommMonoid X] [Module ℝ X] (C : Set X) (f : X → EReal) : Prop :=
  ∀ ⦃x y : X⦄, x ∈ C → y ∈ C →
    ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a • x + b • y ∈ C →
        f (a • x + b • y) ≤ (a : EReal) * f x + (b : EReal) * f y

/-- Concave Jensen inequality for two points of `C` whose weighted combination belongs to `C`. -/
def ERealFunction.IsJensenConcaveOn {X : Type*} [AddCommMonoid X] [Module ℝ X] (C : Set X) (f : X → EReal) : Prop :=
  ∀ ⦃x y : X⦄, x ∈ C → y ∈ C →
    ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a • x + b • y ∈ C →
        (a : EReal) * f x + (b : EReal) * f y ≤ f (a • x + b • y)

/-- Concavity of first sections and convexity of second sections on the corresponding constraint sets. -/
def Bifunction.IsConcaveConvexOn {U X : Type*} [AddCommMonoid U] [Module ℝ U]
    [AddCommMonoid X] [Module ℝ X]
    (C : Set U) (D : Set X)
    (K : U → X → EReal) : Prop :=
  (∀ v ∈ D, ERealFunction.IsJensenConcaveOn C (fun u => K u v)) ∧
    ∀ u ∈ C, ERealFunction.IsJensenConvexOn D (fun v => K u v)

/-- Convexity of first sections and concavity of second sections on the corresponding constraint sets. -/
def Bifunction.IsConvexConcaveOn {U X : Type*} [AddCommMonoid U] [Module ℝ U]
    [AddCommMonoid X] [Module ℝ X]
    (C : Set U) (D : Set X)
    (K : U → X → EReal) : Prop :=
  (∀ v ∈ D, ERealFunction.IsJensenConvexOn C (fun u => K u v)) ∧
    ∀ u ∈ C, ERealFunction.IsJensenConcaveOn D (fun v => K u v)

/-- For a kernel of both orientations on the whole spaces, each first section is concave and convex. -/
lemma Bifunction.firstSection_concave_and_convex
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hK : Bifunction.IsConcaveConvexOn Set.univ Set.univ K)
    (hVC : Bifunction.IsConvexConcaveOn Set.univ Set.univ K)
    (xStar : Fin n → ℝ) :
    ERealFunction.IsJensenConcaveOn (Set.univ : Set (Fin m → ℝ)) (fun u => K u xStar) ∧
      ERealFunction.IsJensenConvexOn (Set.univ : Set (Fin m → ℝ)) (fun u => K u xStar) := by
  -- Step 1: `xStar` belongs to the full second-variable domain, so the concave-convex
  -- hypothesis specializes to concavity of the frozen first-variable section.
  have hxStar_mem : xStar ∈ (Set.univ : Set (Fin n → ℝ)) := by
    simp
  have hConcSection :
      ERealFunction.IsJensenConcaveOn (Set.univ : Set (Fin m → ℝ)) (fun u => K u xStar) :=
    hK.1 xStar hxStar_mem
  -- Step 2: the same full-domain membership lets the convex-concave hypothesis produce
  -- convexity of the frozen first-variable section.
  have hConvSection :
      ERealFunction.IsJensenConvexOn (Set.univ : Set (Fin m → ℝ)) (fun u => K u xStar) :=
    hVC.1 xStar hxStar_mem
  exact ⟨hConcSection, hConvSection⟩

/-- For a kernel of both orientations on the whole spaces, each second section is convex and concave. -/
lemma Bifunction.secondSection_convex_and_concave
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hK : Bifunction.IsConcaveConvexOn Set.univ Set.univ K)
    (hVC : Bifunction.IsConvexConcaveOn Set.univ Set.univ K)
    (u : Fin m → ℝ) :
    ERealFunction.IsJensenConvexOn (Set.univ : Set (Fin n → ℝ)) (fun xStar => K u xStar) ∧
      ERealFunction.IsJensenConcaveOn (Set.univ : Set (Fin n → ℝ)) (fun xStar => K u xStar) := by
  -- Step 1: `u` belongs to the full first-variable domain, so the concave-convex
  -- hypothesis specializes to convexity of the frozen second-variable section.
  have hu_mem : u ∈ (Set.univ : Set (Fin m → ℝ)) := by
    simp
  have hConvSection :
      ERealFunction.IsJensenConvexOn (Set.univ : Set (Fin n → ℝ)) (fun xStar => K u xStar) :=
    hK.2 u hu_mem
  -- Step 2: the same full-domain membership lets the convex-concave hypothesis produce
  -- concavity of the frozen second-variable section.
  have hConcSection :
      ERealFunction.IsJensenConcaveOn (Set.univ : Set (Fin n → ℝ)) (fun xStar => K u xStar) :=
    hVC.2 u hu_mem
  exact ⟨hConvSection, hConcSection⟩

/-- Both orientations on the whole spaces give concavity and convexity of all first sections. -/
lemma Bifunction.firstSections_concave_and_convex
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hK : Bifunction.IsConcaveConvexOn Set.univ Set.univ K)
    (hVC : Bifunction.IsConvexConcaveOn Set.univ Set.univ K) :
    ∀ xStar : Fin n → ℝ,
      ERealFunction.IsJensenConcaveOn (Set.univ : Set (Fin m → ℝ)) (fun u => K u xStar) ∧
        ERealFunction.IsJensenConvexOn (Set.univ : Set (Fin m → ℝ)) (fun u => K u xStar) := by
  -- Step 1: fix a dual vector and reduce to the one-section orientation lemma already proved.
  intro xStar
  exact
    Bifunction.firstSection_concave_and_convex
      (K := K) hK hVC xStar

/-- Both orientations on the whole spaces give convexity and concavity of all second sections. -/
lemma Bifunction.secondSections_convex_and_concave
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hK : Bifunction.IsConcaveConvexOn Set.univ Set.univ K)
    (hVC : Bifunction.IsConvexConcaveOn Set.univ Set.univ K) :
    ∀ u : Fin m → ℝ,
      ERealFunction.IsJensenConvexOn (Set.univ : Set (Fin n → ℝ)) (fun xStar => K u xStar) ∧
        ERealFunction.IsJensenConcaveOn (Set.univ : Set (Fin n → ℝ)) (fun xStar => K u xStar) := by
  -- Step 1: fix a primal vector and reduce to the one-section orientation lemma already proved.
  intro u
  exact
    Bifunction.secondSection_convex_and_concave
      (K := K) hK hVC u

/-- A kernel with both orientations on the whole spaces has convex and concave sections in both coordinates. -/
lemma Bifunction.sections_convex_and_concave
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hK : Bifunction.IsConcaveConvexOn Set.univ Set.univ K)
    (hVC : Bifunction.IsConvexConcaveOn Set.univ Set.univ K) :
    (∀ xStar : Fin n → ℝ,
      ERealFunction.IsJensenConcaveOn (Set.univ : Set (Fin m → ℝ)) (fun u => K u xStar) ∧
        ERealFunction.IsJensenConvexOn (Set.univ : Set (Fin m → ℝ)) (fun u => K u xStar)) ∧
      ∀ u : Fin m → ℝ,
        ERealFunction.IsJensenConvexOn (Set.univ : Set (Fin n → ℝ)) (fun xStar => K u xStar) ∧
          ERealFunction.IsJensenConcaveOn (Set.univ : Set (Fin n → ℝ)) (fun xStar => K u xStar) := by
  constructor
  · -- Step 1: use the uniform first-variable packaging lemma to obtain all frozen first
    -- sections at once.
    exact
      Bifunction.firstSections_concave_and_convex
        (K := K) hK hVC
  · -- Step 2: use the uniform second-variable packaging lemma to obtain all frozen second
    -- sections at once.
    exact
      Bifunction.secondSections_convex_and_concave
        (K := K) hK hVC
