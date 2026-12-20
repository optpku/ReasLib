/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.SliceClosure
public import ReasLib.Data.EReal.Function

/-!
# Lower and upper simple extensions

Both simple extensions agree with the kernel on the constraint product. The
lower extension gives priority to negative infinity off the first constraint
set, and the upper extension gives priority to positive infinity off the
second set. The lower extension is pointwise below the upper one. For real
kernels the module identifies the corresponding section domains under
nonemptiness hypotheses and gives a midpoint obstruction to first-section
convexity of the upper extension.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 33.
-/

@[expose] public section

/-- The lower simple extension is bottom off the first set and top on the first set
when the second argument lies outside its set. -/
noncomputable def Bifunction.lowerSimpleExtension {U X : Type*}
    (C : Set U) (D : Set X)
    (K : U → X → EReal) :
    U → X → EReal :=
  fun u v =>
    @ite EReal (u ∈ C) (Classical.propDecidable _)
      (@ite EReal (v ∈ D) (Classical.propDecidable _) (K u v) ⊤) ⊥

/-- The upper simple extension is top off the second set and bottom on the second set
when the first argument lies outside its set. -/
noncomputable def Bifunction.upperSimpleExtension {U X : Type*}
    (C : Set U) (D : Set X)
    (K : U → X → EReal) :
    U → X → EReal :=
  fun u v =>
    @ite EReal (v ∈ D) (Classical.propDecidable _)
      (@ite EReal (u ∈ C) (Classical.propDecidable _) (K u v) ⊥) ⊤

/-- On the product of the constraint sets, the lower simple extension agrees with the kernel. -/
theorem Bifunction.lowerSimpleExtension_apply_of_mem {U X : Type*} {C : Set U} {D : Set X}
    {K : U → X → EReal} {u : U} {v : X} (hu : u ∈ C) (hv : v ∈ D) :
    Bifunction.lowerSimpleExtension C D K u v = K u v := by
  simp [Bifunction.lowerSimpleExtension, hu, hv]

/-- On the product of the constraint sets, the upper simple extension agrees with the kernel. -/
theorem Bifunction.upperSimpleExtension_apply_of_mem {U X : Type*} {C : Set U} {D : Set X}
    {K : U → X → EReal} {u : U} {v : X} (hu : u ∈ C) (hv : v ∈ D) :
    Bifunction.upperSimpleExtension C D K u v = K u v := by
  simp [Bifunction.upperSimpleExtension, hu, hv]

/-- Pointwise coercion of a real-valued kernel into the extended reals. -/
def erealOfRealBifunction {U X : Type*} (K : U → X → ℝ) : U → X → EReal :=
  fun u => (K u).toEReal

/-- The lower simple extension of a real-valued kernel after coercion to the extended reals. -/
@[reducible] noncomputable def lowerSimpleExtensionOfReal {U X : Type*}
    (C : Set U) (D : Set X) (K : U → X → ℝ) : U → X → EReal :=
  Bifunction.lowerSimpleExtension C D (erealOfRealBifunction K)

/-- The upper simple extension of a real-valued kernel after coercion to the extended reals. -/
@[reducible] noncomputable def upperSimpleExtensionOfReal {U X : Type*}
    (C : Set U) (D : Set X) (K : U → X → ℝ) : U → X → EReal :=
  Bifunction.upperSimpleExtension C D (erealOfRealBifunction K)

/-- A real-valued kernel coerced to the extended reals avoids both infinite endpoints. -/
lemma Bifunction.realKernel_ne_bot_and_ne_top
    {U X : Type*}
    {K : U → X → ℝ} :
    (∀ u xStar, erealOfRealBifunction K u xStar ≠ ⊥) ∧
      (∀ u xStar, erealOfRealBifunction K u xStar ≠ ⊤) := by
  constructor
  · -- Step 1: coercions from `ℝ` to `EReal` never hit the lower infinite endpoint.
    intro u xStar
    exact EReal.coe_ne_bot (K u xStar)
  · -- Step 2: the same coercions also avoid the upper infinite endpoint.
    intro u xStar
    exact EReal.coe_ne_top (K u xStar)

/-- The lower simple extension lies pointwise below the upper simple extension. -/
lemma Bifunction.lowerSimpleExtension_le_upperSimpleExtension
    {U X : Type*}
    {C : Set U}
    {D : Set X}
    {K : U → X → EReal} :
    ∀ (u : U) (xStar : X),
      Bifunction.lowerSimpleExtension C D K u xStar ≤ Bifunction.upperSimpleExtension C D K u xStar := by
  intro u xStar
  -- Step 1: split on the two membership tests controlling the simple-extension formulas.
  by_cases hu : u ∈ C
  · by_cases hxStar : xStar ∈ D
    · -- Step 2: on `C × D`, both extensions reduce to `K`.
      simp [Bifunction.lowerSimpleExtension, Bifunction.upperSimpleExtension, hu, hxStar]
    · -- Step 2: on `C × Dᶜ`, both extensions reduce to `⊤`.
      simp [Bifunction.lowerSimpleExtension, Bifunction.upperSimpleExtension, hu, hxStar]
  · by_cases hxStar : xStar ∈ D
    · -- Step 2: on `Cᶜ × D`, both extensions reduce to `⊥`.
      simp [Bifunction.lowerSimpleExtension, Bifunction.upperSimpleExtension, hu, hxStar]
    · -- Step 2: on `Cᶜ × Dᶜ`, the lower extension is `⊥` and the upper extension is `⊤`.
      simp [Bifunction.lowerSimpleExtension, Bifunction.upperSimpleExtension, hu, hxStar]

/-- On the product of the constraint sets, both extensions agree with the coerced real kernel. -/
lemma Bifunction.simpleExtensionsOfReal_eq_on_product
    {U X : Type*}
    {C : Set U}
    {D : Set X}
    {K : U → X → ℝ}
    {u : U}
    {xStar : X}
    (hu : u ∈ C)
    (hxStar : xStar ∈ D) :
    Bifunction.lowerSimpleExtension C D (fun u' xStar' => (↑(K u' xStar') : EReal)) u xStar =
        ↑(K u xStar) ∧
      Bifunction.upperSimpleExtension C D (fun u' xStar' => (↑(K u' xStar') : EReal)) u xStar =
        ↑(K u xStar) :=
  ⟨Bifunction.lowerSimpleExtension_apply_of_mem hu hxStar,
    Bifunction.upperSimpleExtension_apply_of_mem hu hxStar⟩

/-- The two extensions of a real kernel are ordered everywhere and agree with the
coerced kernel on the product of the constraint sets. -/
lemma Bifunction.simpleExtensionsOfReal_order_and_agreement
    {U X : Type*}
    {C : Set U}
    {D : Set X}
    {K : U → X → ℝ} :
    (∀ (u : U) (xStar : X),
      Bifunction.lowerSimpleExtension C D (fun u' xStar' => (↑(K u' xStar') : EReal)) u xStar ≤
        Bifunction.upperSimpleExtension C D (fun u' xStar' => (↑(K u' xStar') : EReal)) u xStar) ∧
      ∀ ⦃u : U⦄ ⦃xStar : X⦄,
        u ∈ C →
          xStar ∈ D →
            Bifunction.lowerSimpleExtension C D (fun u' xStar' => (↑(K u' xStar') : EReal)) u xStar =
                ↑(K u xStar) ∧
              Bifunction.upperSimpleExtension C D (fun u' xStar' => (↑(K u' xStar') : EReal)) u xStar =
                ↑(K u xStar) := by
  constructor
  · -- Step 1: the global order is exactly the general lower-versus-upper comparison
    -- specialized to the coerced real-valued kernel.
    intro u xStar
    exact
      Bifunction.lowerSimpleExtension_le_upperSimpleExtension
        (C := C) (D := D) (K := fun u' xStar' => (↑(K u' xStar') : EReal)) u xStar
  · -- Step 2: on the product `C × D`, the earlier agreement lemma identifies both simple
    -- extensions with the original real kernel inside `EReal`.
    intro u xStar hu hxStar
    exact
      Bifunction.simpleExtensionsOfReal_eq_on_product
        (C := C) (D := D) (K := K) hu hxStar

/-- For a nonempty second constraint set, the first sections of the lower simple
extension with a nonbottom value are indexed by the first constraint set. -/
lemma Bifunction.lowerExtension_nonbotDomain_eq
    {U X : Type*}
    {C : Set U}
    {D : Set X}
    {K : U → X → ℝ}
    (hD_nonempty : D.Nonempty) :
    {u : U | ∃ xStar : X, lowerSimpleExtensionOfReal C D K u xStar ≠ ⊥} = C := by
  ext u
  constructor
  · intro hu
    -- Step 1: outside `C`, the lower simple extension is identically `⊥`, so any non-`⊥`
    -- witness forces the parameter back into the constraint set.
    by_contra huNot
    rcases hu with ⟨xStar, hxStar⟩
    have hValue : lowerSimpleExtensionOfReal C D K u xStar = ⊥ := by
      simp [lowerSimpleExtensionOfReal, Bifunction.lowerSimpleExtension, huNot]
    exact hxStar hValue
  · intro hu
    -- Step 2: inside `C`, choose any dual point in `D`; on that product point the lower
    -- simple extension is a finite real value, hence not `⊥`.
    rcases hD_nonempty with ⟨xStar, hxStar⟩
    refine ⟨xStar, ?_⟩
    have hValue :
        lowerSimpleExtensionOfReal C D K u xStar = ↑(K u xStar) := by
      simp [lowerSimpleExtensionOfReal, Bifunction.lowerSimpleExtension, hu, hxStar, erealOfRealBifunction]
    rw [hValue]
    exact EReal.coe_ne_bot (K u xStar)

/-- For a nonempty first constraint set, the second sections of the upper simple
extension with a nontop value are indexed by the second constraint set. -/
lemma Bifunction.upperExtension_nontopDomain_eq
    {U X : Type*}
    {C : Set U}
    {D : Set X}
    {K : U → X → ℝ}
    (hC_nonempty : C.Nonempty) :
    {xStar : X | ∃ u : U, upperSimpleExtensionOfReal C D K u xStar ≠ ⊤} = D := by
  ext xStar
  constructor
  · intro hxStar_mem
    -- Step 1: outside `D`, the upper simple extension is identically `⊤`, so any non-`⊤`
    -- witness forces the dual point back into the constraint set.
    by_contra hxStar_not_mem
    rcases hxStar_mem with ⟨u, hu⟩
    have hValue : upperSimpleExtensionOfReal C D K u xStar = ⊤ := by
      simp [upperSimpleExtensionOfReal, Bifunction.upperSimpleExtension, hxStar_not_mem]
    exact hu hValue
  · intro hxStar_mem
    -- Step 2: inside `D`, choose any primal point in `C`; on that product point the upper
    -- simple extension is a finite real value, hence not `⊤`.
    rcases hC_nonempty with ⟨u, hu⟩
    refine ⟨u, ?_⟩
    have hValue :
        upperSimpleExtensionOfReal C D K u xStar = ↑(K u xStar) := by
      simp [upperSimpleExtensionOfReal, Bifunction.upperSimpleExtension, hu, hxStar_mem, erealOfRealBifunction]
    rw [hValue]
    exact EReal.coe_ne_top (K u xStar)

/-- For two nonempty constraint sets, the lower nonbottom and upper nontop section
domains recover the respective constraint sets. -/
lemma Bifunction.simpleExtension_domains_eq
    {U X : Type*}
    {C : Set U}
    {D : Set X}
    {K : U → X → ℝ}
    (hC_nonempty : C.Nonempty)
    (hD_nonempty : D.Nonempty) :
    ({u : U | ∃ xStar : X, lowerSimpleExtensionOfReal C D K u xStar ≠ ⊥} = C) ∧
      ({xStar : X | ∃ u : U, upperSimpleExtensionOfReal C D K u xStar ≠ ⊤} = D) := by
  constructor
  · -- Step 1: the lower simple extension sees exactly the primal constraint set through its
    -- non-`⊥` slices.
    exact
      Bifunction.lowerExtension_nonbotDomain_eq
        (C := C) (D := D) (K := K) hD_nonempty
  · -- Step 2: the upper simple extension likewise sees exactly the dual constraint set
    -- through its non-`⊤` slices.
    exact
      Bifunction.upperExtension_nontopDomain_eq
        (C := C) (D := D) (K := K) hC_nonempty

/-- Off the first constraint set, the upper extension is bottom on the second set
and top elsewhere. -/
lemma Bifunction.upperExtension_eq_off_parameter
    {U X : Type*}
    {C : Set U}
    {D : Set X}
    {K : U → X → ℝ}
    {u : U}
    (hu : u ∉ C) :
    upperSimpleExtensionOfReal C D K u =
      fun xStar : X => @ite EReal (xStar ∈ D) (Classical.propDecidable _) ⊥ ⊤ := by
  -- Step 1: once `u` is outside `C`, the real kernel never appears in the upper extension.
  funext xStar
  by_cases hxStar : xStar ∈ D
  · -- Step 2: on `D`, the off-`C` section is constantly `⊥`.
    simp [upperSimpleExtensionOfReal, Bifunction.upperSimpleExtension, hu, hxStar]
  · -- Step 3: off `D`, the same section is constantly `⊤`.
    simp [upperSimpleExtensionOfReal, Bifunction.upperSimpleExtension, hxStar]

/-- An upper extension section off the first constraint set attains bottom at a point
of the second set and top at a point outside it. -/
lemma Bifunction.upperExtension_mixed_extrema_off_parameter
    {U X : Type*}
    {C : Set U}
    {D : Set X}
    {K : U → X → ℝ}
    {u : U}
    (hu : u ∉ C)
    {xIn xOut : X}
    (hxIn : xIn ∈ D)
    (hxOut : xOut ∉ D) :
    upperSimpleExtensionOfReal C D K u xIn = (⊥ : EReal) ∧
      upperSimpleExtensionOfReal C D K u xOut = (⊤ : EReal) := by
  -- Step 1: rewrite the whole off-`C` section by the indicator-shape formula.
  have hSection :=
    Bifunction.upperExtension_eq_off_parameter
      (C := C) (D := D) (K := K) hu
  constructor
  · -- Step 2: evaluate the rewritten section on a dual point lying in `D`.
    simpa [hxIn] using congrArg (fun g => g xIn) hSection
  · -- Step 3: evaluate it again on a dual point lying outside `D`.
    simpa [hxOut] using congrArg (fun g => g xOut) hSection

/-- At a dual point in the second set, the upper extension section fails Jensen
convexity if an in-set point and an out-of-set point have their midpoint in the first set. -/
lemma Bifunction.upperExtension_section_not_convex_of_midpoint
    {m n : ℕ}
    {C : Set (Fin m → ℝ)}
    {D : Set (Fin n → ℝ)}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {xStar : Fin n → ℝ}
    (hxStar : xStar ∈ D)
    {uIn uOut : Fin m → ℝ}
    (_huIn : uIn ∈ C)
    (huOut : uOut ∉ C)
    (hMidIn : (1 / 2 : ℝ) • uIn + (1 / 2 : ℝ) • uOut ∈ C) :
    ¬ ERealFunction.IsJensenConvexOn (Set.univ : Set (Fin m → ℝ))
      (fun u => upperSimpleExtensionOfReal C D K u xStar) := by
  intro hConv
  have hMidIn' : ((2⁻¹ : ℝ) • uIn + (2⁻¹ : ℝ) • uOut) ∈ C := by
    simpa using hMidIn
  have hHalfNonneg : 0 ≤ (1 / 2 : ℝ) := by
    norm_num
  have hHalfAdd : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 := by
    norm_num
  have hJensen :=
    hConv (x := uIn) (y := uOut) (by simp) (by simp)
      hHalfNonneg hHalfNonneg hHalfAdd (by simp)
  have hMidFinite :
      upperSimpleExtensionOfReal C D K ((1 / 2 : ℝ) • uIn + (1 / 2 : ℝ) • uOut) xStar =
        ↑(K ((1 / 2 : ℝ) • uIn + (1 / 2 : ℝ) • uOut) xStar) := by
    -- Step 1: at a midpoint returning to `C`, the frozen section is a finite real value.
    simp [upperSimpleExtensionOfReal, Bifunction.upperSimpleExtension, erealOfRealBifunction, hMidIn', hxStar]
  have hOutBot : upperSimpleExtensionOfReal C D K uOut xStar = (⊥ : EReal) := by
    -- Step 2: the out-of-`C` endpoint collapses to `⊥`.
    simp [upperSimpleExtensionOfReal, Bifunction.upperSimpleExtension, huOut, hxStar]
  have hLeBot :
      (↑(K ((1 / 2 : ℝ) • uIn + (1 / 2 : ℝ) • uOut) xStar) : EReal) ≤ (⊥ : EReal) := by
    -- Step 3: Jensen bounds the finite midpoint value by a right-hand side whose second
    -- term is a positive multiple of `⊥`, so the whole right-hand side collapses to `⊥`.
    have hHalfPos : 0 < (1 / 2 : ℝ) := by
      norm_num
    have hScaledBot : (((1 / 2 : ℝ) : EReal) * (⊥ : EReal)) = (⊥ : EReal) := by
      exact EReal.coe_mul_bot_of_pos hHalfPos
    have hRightBot :
        (((1 / 2 : ℝ) : EReal) * upperSimpleExtensionOfReal C D K uIn xStar +
          ((1 / 2 : ℝ) : EReal) * upperSimpleExtensionOfReal C D K uOut xStar) = (⊥ : EReal) := by
      calc
        (((1 / 2 : ℝ) : EReal) * upperSimpleExtensionOfReal C D K uIn xStar +
            ((1 / 2 : ℝ) : EReal) * upperSimpleExtensionOfReal C D K uOut xStar)
            = (((1 / 2 : ℝ) : EReal) * upperSimpleExtensionOfReal C D K uIn xStar +
                ((1 / 2 : ℝ) : EReal) * (⊥ : EReal)) := by
                  rw [hOutBot]
        _ = (((1 / 2 : ℝ) : EReal) * upperSimpleExtensionOfReal C D K uIn xStar + ⊥) := by
              rw [hScaledBot]
        _ = ⊥ := by
              rw [EReal.add_bot]
    calc
      (↑(K ((1 / 2 : ℝ) • uIn + (1 / 2 : ℝ) • uOut) xStar) : EReal)
          = upperSimpleExtensionOfReal C D K ((1 / 2 : ℝ) • uIn + (1 / 2 : ℝ) • uOut) xStar := by
              exact hMidFinite.symm
      _ ≤
          (((1 / 2 : ℝ) : EReal) * upperSimpleExtensionOfReal C D K uIn xStar +
            ((1 / 2 : ℝ) : EReal) * upperSimpleExtensionOfReal C D K uOut xStar) := by
              exact hJensen
      _ = ⊥ := hRightBot
  exact EReal.coe_ne_bot _ (le_bot_iff.mp hLeBot)

/-- An in-set and out-of-set pair with midpoint in the first set rules out global
convex-concave orientation of the upper extension when the second set contains a dual point. -/
lemma Bifunction.upperExtension_not_convexConcave_of_midpoint
    {m n : ℕ}
    {C : Set (Fin m → ℝ)}
    {D : Set (Fin n → ℝ)}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {xStar : Fin n → ℝ}
    (hxStar : xStar ∈ D)
    {uIn uOut : Fin m → ℝ}
    (huIn : uIn ∈ C)
    (huOut : uOut ∉ C)
    (hMidIn : (1 / 2 : ℝ) • uIn + (1 / 2 : ℝ) • uOut ∈ C) :
    ¬ Bifunction.IsConvexConcaveOn (Set.univ : Set (Fin m → ℝ)) (Set.univ : Set (Fin n → ℝ))
      (upperSimpleExtensionOfReal C D K) := by
  intro hConvexConcave
  exact
    Bifunction.upperExtension_section_not_convex_of_midpoint
      (C := C) (D := D) (K := K) (xStar := xStar) hxStar huIn huOut hMidIn
      (hConvexConcave.1 xStar (by simp))

/-- An in-set and out-of-set pair with midpoint in the first set, and a dual point in
the second set, rule out the convex-concave upper closedness branch. -/
lemma Bifunction.upperExtension_not_upperClosed_right_of_midpoint
    {m n : ℕ}
    {C : Set (Fin m → ℝ)}
    {D : Set (Fin n → ℝ)}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {xStar : Fin n → ℝ}
    (hxStar : xStar ∈ D)
    {uIn uOut : Fin m → ℝ}
    (huIn : uIn ∈ C)
    (huOut : uOut ∉ C)
    (hMidIn : (1 / 2 : ℝ) • uIn + (1 / 2 : ℝ) • uOut ∈ C) :
    ¬ (Bifunction.IsConvexConcaveOn (Set.univ : Set (Fin m → ℝ)) (Set.univ : Set (Fin n → ℝ))
          (upperSimpleExtensionOfReal C D K) ∧
        Bifunction.concaveClosureInSecond (Bifunction.convexClosureInFirst (upperSimpleExtensionOfReal C D K)) =
          upperSimpleExtensionOfReal C D K) := by
  intro hUpperBranch
  -- Step 1: the closure identity carried by the right-hand upper-closed branch is irrelevant
  -- once the midpoint witness has already ruled out the required convex-concave shape.
  exact
    Bifunction.upperExtension_not_convexConcave_of_midpoint
      (C := C) (D := D) (K := K) (xStar := xStar) hxStar huIn huOut hMidIn hUpperBranch.1
