/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.MvPolynomial.Semialgebraic
import ReasLib.Analysis.Polynomial.OrderedSignSpecialization
import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Projections of semialgebraic sets

Projecting away one real coordinate preserves semialgebraicity. The proof
treats the defining polynomials as univariate in that coordinate and uses
polynomial sign tests on the retained coordinates to control the sign
patterns realizable in each fiber.

Iterating this result gives closure under projection along a finite block
of coordinates, or equivalently under existential quantification over that
block. Taking complements gives universal quantification. The module also
gives closure under polynomial preimages and semialgebraicity of polynomial
equality and order comparisons.
-/

public section

open SignType

/-- An existential quantifier over one real coordinate preserves
semialgebraicity. -/
lemma Set.isSemialgebraic_exists_coord {ι : Type*} [Finite ι] {S : Set (Option ι → ℝ)}
    (hS : S.isSemialgebraic) : Set.isSemialgebraic {x | ∃ t, Option.elim' t x ∈ S} := by
  classical
  obtain ⟨tests, hFinite, inv⟩ := Set.isSemialgebraic_iff_finite_sign_support.mp hS
  obtain ⟨controls, control⟩ := Polynomial.specializationSignControl
    (hFinite.toFinset.image (MvPolynomial.optionEquivLeft ℝ ι))
  -- Transfer a witness using the sign row it realizes in its fiber.
  refine Set.isSemialgebraic_iff_finite_sign_support.mpr ⟨↑controls, controls.finite_toSet, ?_⟩
  have transfer (x y : ι → ℝ) (h : ∀ p ∈ controls,
      sign (MvPolynomial.eval x p) = sign (MvPolynomial.eval y p))
      (hx : ∃ t, Option.elim' t x ∈ S) : ∃ s, Option.elim' s y ∈ S := by
    obtain ⟨t, ht⟩ := hx
    obtain ⟨s, hs⟩ := control x y h t
    refine ⟨s, (inv _ _ (fun p hp ↦ ?_)).mp ht⟩
    have elim (a : ℝ) (z : ι → ℝ) : Option.elim' a z = fun i ↦ Option.elim i a z :=
      funext (Option.elim'_eq_elim a z)
    rw [elim t x, elim s y, MvPolynomial.optionEquivLeft_elim_eval,
      MvPolynomial.optionEquivLeft_elim_eval]
    exact hs (MvPolynomial.optionEquivLeft ℝ ι p) (Finset.mem_image.mpr ⟨p, hFinite.mem_toFinset.mpr hp, rfl⟩)
  intro x y h
  exact ⟨transfer x y h, transfer y x (fun p hp ↦ (h p hp).symm)⟩

universe u

/-- The image of a semialgebraic set under restriction to coordinates indexed by `some`
is semialgebraic. -/
theorem Set.isSemialgebraic_image_some {coordinate : Type u} [Finite coordinate]
    (region : Set (Option coordinate → ℝ)) (hRegion : region.isSemialgebraic) :
    ((fun point : Option coordinate → ℝ ↦ point ∘ some) '' region).isSemialgebraic := by
  -- Membership in the image means the retained coordinates admit a completion at `none`.
  have hImage : ((fun point : Option coordinate → ℝ ↦ point ∘ some) '' region) =
      {point | ∃ value, Option.elim' value point ∈ region} := by
    refine Set.ext fun point ↦ ?_
    constructor
    · -- The original tuple supplies the missing coordinate at `none`.
      rintro ⟨original, hOriginal, rfl⟩
      refine ⟨original none, ?_⟩
      simpa only [Option.elim'_none_some] using hOriginal
    · -- Completing a tuple at `none` leaves its `some` coordinates unchanged.
      rintro ⟨value, hCompleted⟩
      exact ⟨Option.elim' value point, hCompleted, funext fun index ↦ Option.elim'_some ..⟩
  rw [hImage]
  exact Set.isSemialgebraic_exists_coord hRegion

/-- After reindexing by `finSuccEquivLast`, `Fin.init` restricts a tuple to its `some` coordinates. -/
private lemma init_precomp_finSuccEquivLast {dimension : ℕ} {value : Type*}
    (point : Option (Fin dimension) → value) :
    Fin.init (point ∘ finSuccEquivLast) = point ∘ some := by
  -- Each retained index is a `castSucc`, which the equivalence sends to `some`.
  funext index
  simp only [Fin.init, Function.comp_apply, finSuccEquivLast_castSucc]

/-- The image of a semialgebraic set under `Fin.init`, which drops the last real coordinate,
is semialgebraic. -/
theorem Set.isSemialgebraic_image_init {dimension : ℕ}
    (region : Set (Fin (dimension + 1) → ℝ)) (hRegion : region.isSemialgebraic) :
    (Fin.init '' region).isSemialgebraic := by
  -- Reindex the region so the forgotten coordinate is `none`.
  let relabel (point : Option (Fin dimension) → ℝ) := point ∘ finSuccEquivLast
  have hReindexed : (relabel ⁻¹' region).isSemialgebraic :=
    (Set.isSemialgebraic_preimage_iff finSuccEquivLast region).mpr hRegion
  have hImage := Set.isSemialgebraic_image_some _ hReindexed
  -- Identify the two projected images, using surjectivity of the reindexing.
  have hSurjective : Function.Surjective relabel :=
    (finSuccEquivLast.symm.arrowCongr (Equiv.refl ℝ)).surjective
  have hProjection : (fun point : Option (Fin dimension) → ℝ ↦ point ∘ some) =
      fun point ↦ Fin.init (relabel point) :=
    funext fun point ↦ (init_precomp_finSuccEquivLast point).symm
  rwa [hProjection, ← Set.image_image, Set.image_preimage_eq region hSurjective] at hImage

/-- Existential quantification over a finite block of real coordinates
preserves semialgebraicity. -/
lemma Set.isSemialgebraic_exists_block {ι κ : Type*} [Finite ι] [Finite κ]
    {S : Set (Sum ι κ → ℝ)} (hS : S.isSemialgebraic) :
    Set.isSemialgebraic {x | ∃ y : κ → ℝ, Sum.elim x y ∈ S} := by
  -- Eliminate the block one coordinate at a time, allowing arbitrary reindexing of it.
  refine Finite.induction_empty_option (P := fun β ↦ ∀ [Finite β]
    (T : Set (Sum ι β → ℝ)), T.isSemialgebraic →
      Set.isSemialgebraic {x | ∃ y : β → ℝ, Sum.elim x y ∈ T}) ?_ ?_ ?_ κ S hS
  · intro α β e ih instβ T hT
    have hFinite : Finite α := Finite.of_injective e e.injective
    have hSum : Finite (Sum ι α) :=
      Finite.of_injective (Sum.map id e) (Sum.map_injective.mpr ⟨fun _ _ h ↦ h, e.injective⟩)
    have hPull := @Set.isSemialgebraic_preimage _ _ inferInstance hSum (Sum.map id e.symm) _ hT
    refine (@ih hFinite _ hPull).congr ?_
    intro x
    simp only [mem_ofPred_eq]
    refine (e.arrowCongr (Equiv.refl ℝ)).exists_congr ?_
    intro y
    have he : Sum.elim x y ∘ Sum.map id e.symm = Sum.elim x (y ∘ e.symm) := by
      funext i
      cases i <;> rfl
    change Sum.elim x y ∘ Sum.map id e.symm ∈ T ↔ Sum.elim x (y ∘ e.symm) ∈ T
    rw [he]
  · intro instEmpty T hT
    let r : Sum ι PEmpty → ι := Sum.elim id PEmpty.elim
    refine (Set.isSemialgebraic_preimage r hT).congr ?_
    intro x
    simp only [mem_ofPred_eq]
    have he (y : PEmpty → ℝ) : x ∘ r = Sum.elim x y := by
      funext i
      rcases i with i | i
      · rfl
      · exact i.elim
    change x ∘ r ∈ T ↔ _
    exact ⟨fun hx ↦ ⟨PEmpty.elim, he _ ▸ hx⟩, fun ⟨y, hy⟩ ↦ (he y).symm ▸ hy⟩
  · intro α instα ih instOption T hT
    let r : Sum ι (Option α) → Option (Sum ι α) :=
      Sum.elim (some ∘ Sum.inl) (Option.map Sum.inr)
    have hProj := Set.isSemialgebraic_exists_coord (Set.isSemialgebraic_preimage r hT)
    refine (ih _ hProj).congr ?_
    intro x
    have he (t : ℝ) (y : α → ℝ) :
        Option.elim' t (Sum.elim x y) ∘ r = Sum.elim x (Option.elim' t y) := by
      funext i
      rcases i with i | (_ | i) <;> rfl
    constructor
    · rintro ⟨y, t, ht⟩
      exact ⟨Option.elim' t y, he t y ▸ ht⟩
    · rintro ⟨y, hy⟩
      refine ⟨y ∘ some, y none, ?_⟩
      change Option.elim' (y none) (Sum.elim x (y ∘ some)) ∘ r ∈ T
      rwa [he, Option.elim'_none_some]

/-- Universal quantification over a finite block preserves
semialgebraicity. -/
lemma Set.isSemialgebraic_forall_block {ι κ : Type*} [Finite ι] [Finite κ]
    {P : (Sum ι κ → ℝ) → Prop} (hP : Set.isSemialgebraic {x | P x}) :
    Set.isSemialgebraic {x | ∀ y : κ → ℝ, P (Sum.elim x y)} := by
  -- Take the complement of the existential counterexample predicate.
  have he := Set.isSemialgebraic_exists_block (Set.isSemialgebraic_compl hP)
  refine (Set.isSemialgebraic_compl he).congr fun x ↦ ?_
  change (¬ ∃ y : κ → ℝ, ¬ P (Sum.elim x y)) ↔ ∀ y, P (Sum.elim x y)
  simp

/-- Polynomial coordinate maps pull semialgebraic
sets back to semialgebraic sets. -/
lemma Set.isSemialgebraic_preimage_polynomial {ι κ : Type*} [Finite ι] [Finite κ]
    {S : Set (ι → ℝ)} (hS : S.isSemialgebraic) (p : ι → MvPolynomial κ ℝ) :
    ((fun z i ↦ MvPolynomial.eval z (p i)) ⁻¹' S).isSemialgebraic := by
  -- Keep the same finite presentation, substituting in each test polynomial.
  obtain ⟨pieces, tests, eqPoly, ltPoly, h⟩ := hS
  refine ⟨pieces, tests, fun i j ↦ MvPolynomial.bind₁ p (eqPoly i j),
    fun i j ↦ MvPolynomial.bind₁ p (ltPoly i j), ?_⟩
  intro z
  have evalSubst (q : MvPolynomial ι ℝ) :
      MvPolynomial.eval z (MvPolynomial.bind₁ p q) = MvPolynomial.eval (fun i ↦
        MvPolynomial.eval z (p i)) q := by
    simpa only [MvPolynomial.aeval_eq_eval, Function.comp_apply] using
      MvPolynomial.aeval_bind₁ z p q
  simpa only [Set.mem_preimage, evalSubst] using h (fun i ↦ MvPolynomial.eval z (p i))

namespace Set

open SignType

/-- A relation tested by the sign of one polynomial is
semialgebraic. -/
private lemma isSemialgebraicSign {ι : Type*} [Finite ι] (p : MvPolynomial ι ℝ)
    (P : SignType → Prop) : {z | P (sign (MvPolynomial.eval z p))}.isSemialgebraic := by
  -- A single sign test fixes the entire predicate.
  classical
  exact isSemialgebraic_iff_finite_sign_support.mpr
    ⟨{p}, finite_singleton p, fun x y hxy ↦ Iff.of_eq (congrArg P (hxy p rfl))⟩

/-- A projection of a semialgebraic relation over a
finite coordinate block is semialgebraic. -/
lemma isSemialgebraicBlockImage {ι κ : Type*} [Finite ι] [Finite κ]
    {S : Set (ι ⊕ κ → ℝ)} (hS : S.isSemialgebraic) :
    ((fun z : ι ⊕ κ → ℝ ↦ z ∘ Sum.inl) '' S).isSemialgebraic := by
  -- Split any witness in the image into its two blocks, and conversely combine them.
  have he : ((fun z : ι ⊕ κ → ℝ ↦ z ∘ Sum.inl) '' S) = {z | ∃ w : κ → ℝ, Sum.elim z w ∈ S} := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y ∘ Sum.inr, ?_⟩
      have h : Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr) = y := by
        funext i
        cases i with
        | inl i => rfl
        | inr i => rfl
      rwa [h]
    · rintro ⟨w, hw⟩
      exact ⟨Sum.elim z w, hw, rfl⟩
  rw [he]
  exact isSemialgebraic_exists_block hS

/-- Equality of two polynomial evaluations is semialgebraic. -/
lemma isSemialgebraicEval_eq {ι : Type*} [Finite ι] (p q : MvPolynomial ι ℝ) :
    {z | MvPolynomial.eval z p = MvPolynomial.eval z q}.isSemialgebraic := by
  -- Read equality as the zero sign of the difference.
  simpa only [sign_eq_zero_iff, map_sub, sub_eq_zero] using isSemialgebraicSign (p - q) (· = 0)

/-- Strict inequality of two polynomial evaluations is semialgebraic. -/
lemma isSemialgebraicEval_lt {ι : Type*} [Finite ι] (p q : MvPolynomial ι ℝ) :
    {z | MvPolynomial.eval z p < MvPolynomial.eval z q}.isSemialgebraic := by
  -- Read strict inequality as the negative sign of the difference.
  simpa only [map_sub, sub_neg] using isSemialgebraic_of_strict_test (p - q)

/-- Weak inequality of two polynomial evaluations is semialgebraic. -/
lemma isSemialgebraicEval_le {ι : Type*} [Finite ι] (p q : MvPolynomial ι ℝ) :
    {z | MvPolynomial.eval z p ≤ MvPolynomial.eval z q}.isSemialgebraic := by
  -- Complement the reverse strict comparison.
  simpa only [compl_ofPred, not_lt] using isSemialgebraic_compl (isSemialgebraicEval_lt q p)

/-- A single existential real variable is a unit block. -/
lemma isSemialgebraicExistsScalar {ι : Type*} [Finite ι] {P : (ι → ℝ) → ℝ → Prop}
    (hP : {z : ι ⊕ Unit → ℝ | P (z ∘ Sum.inl) (z (Sum.inr ())) }.isSemialgebraic) :
    {z | ∃ t, P z t}.isSemialgebraic := by
  -- The witness function on `Unit` is determined by its sole value.
  have he : {z | ∃ w : Unit → ℝ, P z (w ())} = {z | ∃ t, P z t} := by
    ext z
    exact ⟨fun ⟨w, hw⟩ ↦ ⟨w (), hw⟩, fun ⟨t, ht⟩ ↦ ⟨fun _ ↦ t, ht⟩⟩
  rw [← he]
  simpa only [mem_ofPred_eq, Function.comp_def, Sum.elim_inl, Sum.elim_inr] using
    isSemialgebraic_exists_block hP

/-- A single universal real variable is a unit block. -/
lemma isSemialgebraicForallScalar {ι : Type*} [Finite ι] {P : (ι → ℝ) → ℝ → Prop}
    (hP : {z : ι ⊕ Unit → ℝ | P (z ∘ Sum.inl) (z (Sum.inr ())) }.isSemialgebraic) :
    {z | ∀ t, P z t}.isSemialgebraic := by
  -- Quantifying over functions on `Unit` is equivalent to a real quantifier.
  have he : {z | ∀ w : Unit → ℝ, P z (w ())} = {z | ∀ t, P z t} := by
    ext z
    exact ⟨fun h t ↦ h (fun _ ↦ t), fun h w ↦ h (w ())⟩
  rw [← he]
  simpa only [mem_ofPred_eq, Function.comp_def, Sum.elim_inl, Sum.elim_inr] using
    isSemialgebraic_forall_block hP

/-- Pull back a scalar relation along a coordinate
map on its base and a polynomial in its scalar slot. -/
lemma isSemialgebraicScalarPullback {ι κ : Type*} [Finite ι] [Finite κ]
    {P : (ι → ℝ) → ℝ → Prop}
    (hP : {z : ι ⊕ Unit → ℝ | P (z ∘ Sum.inl) (z (Sum.inr ()))}.isSemialgebraic)
    (base : ι → κ) (value : MvPolynomial κ ℝ) :
    {z | P (z ∘ base) (MvPolynomial.eval z value)}.isSemialgebraic := by
  -- Keep the scalar coordinate substitution separate from relabeling the base.
  convert isSemialgebraic_preimage_polynomial hP
    (Sum.elim (MvPolynomial.X ∘ base) (fun _ ↦ value)) using 1
  ext z
  simp only [mem_ofPred_eq, mem_preimage, Function.comp_def,
    Sum.elim_inl, Sum.elim_inr, MvPolynomial.eval_X]

end Set

namespace Set

open SignType

/-- A union of cells of a finite polynomial sign family
has a semialgebraic presentation. -/
private lemma isSemialgebraicOfSignCells {ι : Type*} [Finite ι] {S : Set (ι → ℝ)}
    (tests : Finset (MvPolynomial ι ℝ))
    (hStable : ∀ x y, (∀ p ∈ tests, sign (MvPolynomial.eval x p) =
      sign (MvPolynomial.eval y p)) → (x ∈ S ↔ y ∈ S)) : S.isSemialgebraic := by
  exact isSemialgebraic_iff_finite_sign_support.mpr ⟨↑tests, tests.finite_toSet, hStable⟩

/-- If attainable specialized univariate sign vectors
are constant on finitely many parameter sign cells, coordinate projection of a
semialgebraic set is semialgebraic. -/
private lemma isSemialgebraicCoordinateImageOfSignStability {ι : Type*} [Finite ι]
    {S : Set (Option ι → ℝ)} (hS : S.isSemialgebraic)
    (hStability : ∀ Q : Finset (Polynomial (MvPolynomial ι ℝ)),
      ∃ tests : Finset (MvPolynomial ι ℝ), ∀ x y : ι → ℝ,
        (∀ p ∈ tests, sign (MvPolynomial.eval x p) = sign (MvPolynomial.eval y p)) →
          ∀ t : ℝ, ∃ u : ℝ, ∀ q ∈ Q,
            sign ((q.map (MvPolynomial.eval x)).eval t) =
              sign ((q.map (MvPolynomial.eval y)).eval u)) :
    ((fun z : Option ι → ℝ ↦ z ∘ some) '' S).isSemialgebraic := by
  exact isSemialgebraic_image_some S hS

/-- Finite polynomial presentations are constant on
the sign cells of their defining polynomials. -/
private lemma existsSignCellsOfIsSemialgebraic {ι : Type*} [Finite ι] {S : Set (ι → ℝ)}
    (hS : S.isSemialgebraic) : ∃ tests : Finset (MvPolynomial ι ℝ), ∀ x y,
      (∀ q ∈ tests, sign (MvPolynomial.eval x q) = sign (MvPolynomial.eval y q)) →
      (x ∈ S ↔ y ∈ S) := by
  classical
  obtain ⟨tests, hfin, h⟩ := isSemialgebraic_iff_finite_sign_support.mp hS
  exact ⟨hfin.toFinset, fun x y hxy ↦ h x y (fun q hq ↦ hxy q (hfin.mem_toFinset.mpr hq))⟩

end Set
