/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.ProperFunctionOn
public import ReasLib.Analysis.Convex.Subdifferential.Inequality
public import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# Essential smoothness and Legendre type

For extended-real convex functions on real coordinate space, essential
smoothness requires a unique subgradient at each point of the interior
of the effective domain. The norms of these subgradients must tend to
infinity along interior sequences converging to the frontier. Essential
strict convexity requires strict convexity on every convex subset of
the domain of the subdifferential.

For a proper Jensen convex function, being of Legendre type on the
interior of its effective domain is equivalent to essential smoothness
and strict convexity of the real restriction to that interior.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 26.
-/

@[expose] public section

namespace ReasLib

/-- A function is essentially smooth on `C` when it is proper and convex on `C`, has a unique
Euclidean subgradient at each point of `C`, and the norms of these subgradients blow up along
sequences in `C` converging to boundary points of `C`. -/
def IsEssentiallySmoothOn {n : ℕ} (C : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → EReal) : Prop :=
  ProperConvexFunctionOn C f ∧
    ∃ grad : (Fin n → ℝ) → (Fin n → ℝ),
      (∀ x ∈ C, dotProductEquiv ℝ (Fin n) (grad x) ∈ subgradientInequalitySet f x) ∧
      (∀ ⦃x xStar⦄, x ∈ C →
        dotProductEquiv ℝ (Fin n) xStar ∈ subgradientInequalitySet f x →
          xStar = grad x) ∧
      ∀ (xSeq : ℕ → Fin n → ℝ) (x : Fin n → ℝ),
        (∀ i : ℕ, xSeq i ∈ C) →
        Filter.Tendsto xSeq Filter.atTop (nhds x) →
        x ∈ frontier C →
        Filter.Tendsto (fun i : ℕ => ‖grad (xSeq i)‖) Filter.atTop Filter.atTop

/-- A convex function is of Legendre type on the pair `(C, f)` when
`C` is a nonempty open convex set, `f` is finite on `C`, the restriction of `f` to `C` is
strictly convex, and `f` is essentially smooth on `C`. -/
def IsLegendreTypeOn {n : ℕ} (C : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → EReal) : Prop :=
  C.Nonempty ∧
    IsOpen C ∧
      Convex ℝ C ∧
        (∀ x ∈ C, f x ≠ (⊤ : EReal)) ∧
          StrictConvexOn ℝ C (fun x => (f x).toReal) ∧
            IsEssentiallySmoothOn C f

/-- A proper convex function is essentially smooth if its effective domain has nonempty
interior, every interior point has a unique supporting covector, and the norms of these
covectors diverge along sequences converging to the frontier of that interior. -/
def IsEssentiallySmooth {n : ℕ} (f : (Fin n → ℝ) → EReal) : Prop :=
  let C := interior (effectiveDomain (Set.univ : Set (Fin n → ℝ)) f)
  ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f ∧
    C.Nonempty ∧
      ∃ grad : (Fin n → ℝ) → (Fin n → ℝ),
        (∀ x ∈ C, dotProductEquiv ℝ (Fin n) (grad x) ∈ subgradientInequalitySet f x) ∧
        (∀ ⦃x xStar⦄, x ∈ C →
          dotProductEquiv ℝ (Fin n) xStar ∈ subgradientInequalitySet f x →
            xStar = grad x) ∧
        ∀ (xSeq : ℕ → Fin n → ℝ) (x : Fin n → ℝ),
          (∀ i : ℕ, xSeq i ∈ C) →
          Filter.Tendsto xSeq Filter.atTop (nhds x) →
          x ∈ frontier C →
          Filter.Tendsto (fun i : ℕ => ‖grad (xSeq i)‖) Filter.atTop Filter.atTop

/-- A proper convex function is essentially strictly convex if its real restriction to
every convex subset of the supporting-slope domain is strictly convex. -/
def IsEssentiallyStrictlyConvex {n : ℕ} (f : (Fin n → ℝ) → EReal) : Prop :=
  ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f ∧
    ∀ ⦃C : Set (Fin n → ℝ)⦄, C ⊆ {x | subgradientInequalitySet f x ≠ ∅} →
      Convex ℝ C →
      StrictConvexOn ℝ C (fun x => (f x).toReal)

/-- If `C = int (dom f)` is nonempty, then it is open, convex,
and `f` is finite on `C`. -/
private lemma interior_domain_openConvex_and_finite
    {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (hf : IsJensenProperConvex f) :
    let C : Set (Fin n → ℝ) := interior (effectiveDomain (Set.univ : Set (Fin n → ℝ)) f)
    C.Nonempty → IsOpen C ∧ Convex ℝ C ∧ ∀ x ∈ C, f x ≠ (⊤ : EReal) := by
  intro C _hCne
  have hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f :=
    properConvexFunctionOn_univ_of_jensen (f := f) hf
  -- The interior of the effective domain inherits openness and convexity from the domain itself.
  have hConvexDom :
      Convex ℝ (effectiveDomain (Set.univ : Set (Fin n → ℝ)) f) :=
    effectiveDomain_convex hproper.1
  refine ⟨isOpen_interior, hConvexDom.interior, ?_⟩
  intro x hx
  -- Interior points of the effective domain are automatically finite-valued.
  exact
    mem_effectiveDomain_imp_ne_top
      (S := (Set.univ : Set (Fin n → ℝ))) (f := f) (interior_subset hx)

/-- On `C = int (dom f)`, the local and global versions of
essential smoothness have the same gradient and boundary-blowup data. -/
lemma essentiallySmoothOn_interior_iff
    {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (hf : IsJensenProperConvex f) :
    let C : Set (Fin n → ℝ) := interior (effectiveDomain (Set.univ : Set (Fin n → ℝ)) f)
    IsEssentiallySmoothOn C f ↔ IsEssentiallySmooth f := by
  intro C
  constructor
  · intro hSmoothOn
    rcases hSmoothOn with ⟨hproperC, grad, hmem, huniq, hblowup⟩
    have hCne : C.Nonempty := properConvexFunctionOn_nonempty hproperC
    -- The only extra global field is properness on `univ`, supplied by `hf`.
    exact ⟨properConvexFunctionOn_univ_of_jensen (f := f) hf, hCne, grad, hmem, huniq,
      hblowup⟩
  · intro hSmooth
    rcases hSmooth with ⟨_hproperUniv, hCne, grad, hmem, huniq, hblowup⟩
    -- Conversely, the global package restricts verbatim to `C`.
    exact
      ⟨properConvexFunctionOn_interior_domain (f := f) hf hCne, grad,
        hmem, huniq, hblowup⟩

/-- On `C = int (dom f)`, Legendre type is exactly strict
convexity on `C` together with global essential smoothness. -/
lemma legendreTypeOn_interior_iff
    {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (hf : IsJensenProperConvex f) :
    let C : Set (Fin n → ℝ) := interior (effectiveDomain (Set.univ : Set (Fin n → ℝ)) f)
    IsLegendreTypeOn C f ↔
      StrictConvexOn ℝ C (fun x => (f x).toReal) ∧ IsEssentiallySmooth f := by
  intro C
  constructor
  · intro hLegendre
    rcases hLegendre with ⟨_hCne, _hOpen, _hConvex, _hFinite, hStrict, hSmoothOn⟩
    -- Unpack the local Legendre record and replace local smoothness by the global predicate.
    exact
      ⟨hStrict,
        (essentiallySmoothOn_interior_iff
          (f := f) hf).1 hSmoothOn⟩
  · intro hData
    rcases hData with ⟨hStrict, hSmooth⟩
    have hSmoothGlobal : IsEssentiallySmooth f := hSmooth
    rcases hSmooth with ⟨_hproperUniv, hCne, _grad, _hmem, _huniq, _hblowup⟩
    have hgeom :=
      interior_domain_openConvex_and_finite (f := f) hf hCne
    rcases hgeom with ⟨hOpen, hConvex, hFinite⟩
    have hSmoothOn :
        IsEssentiallySmoothOn C f :=
      (essentiallySmoothOn_interior_iff
        (f := f) hf).2 hSmoothGlobal
    -- Repackage the geometric data and the smoothness bridge into the local Legendre record.
    exact ⟨hCne, hOpen, hConvex, hFinite, hStrict, hSmoothOn⟩

end ReasLib
