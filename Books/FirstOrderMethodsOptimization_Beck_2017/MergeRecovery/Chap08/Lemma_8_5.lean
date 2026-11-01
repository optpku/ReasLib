import ReasLib.Analysis.Convex.Subdifferential.InnerProduct
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Lemma_2_1
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_1
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_4
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_3
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Lemma_8_5
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap04.Theorem_4_10
import Mathlib.Data.Real.Sign
import ReasLib.MergeRecovery.PrivateAccess

open InnerProductSpace (toDualMap)
open WithLp (toLp ofLp)

noncomputable section

section

local notation "E" => EuclideanSpace ℝ (Fin 2)

/- Lemma 8.5 is `source-facing` in the chapter's two-dimensional Wolfe example. Domain sampling
uses the Chapter 2 support-function owner `support_function`, its Euclidean specialization from
`Lemma_2_1`, and the Chapter 3 vector-side owner `innerProductSubdifferentialAt`. The textbook's
objects are already concrete, so this file keeps that concrete `ℝ × ℝ` model: an explicit support
set `C`, the explicit piecewise function from (8.5), and three atomic theorem statements for
parts (a), (b), and (c). -/

/- The truncated ellipsoidal set `C` from Wolfe's example. -/
lemma source0_mem_euclideanSubdifferentialAt_wolfe_example_function_iff
    (γ : ℝ) (hγ : 0 < γ) (x z : E) :
    z ∈ innerProductSubdifferentialAt (wolfe_example_function γ) x ↔
      z ∈ wolfe_example_support_set γ ∧
        (((toDualMap ℝ E x) z : ℝ) : EReal) =
          support_function (wolfe_example_support_set γ) (toDualMap ℝ E x) := by
  -- Rewrite `f` as the support function `σ_C`, then apply Fenchel--Young equality and collapse
  -- the conjugate to the indicator of `C`.
  rcases wolfe_example_support_set_nonempty_closed_convex γ hγ with ⟨hCne, _, _⟩
  have hne_bot :
      ∀ w : E,
        (fun y : E ↦ support_function (wolfe_example_support_set γ) (toDualMap ℝ E y)) w ≠ ⊥ := by
    intro w
    simpa using
      support_function_ne_bot (wolfe_example_support_set γ) hCne
        (toDualMap ℝ E w : Module.Dual ℝ E)
  constructor
  · intro hz
    rw [mem_innerProductSubdifferentialAt_iff, subdifferentialAt, mem_strongDualSubdifferential] at hz
    have hz_support :
        ((toDualMap ℝ E z : StrongDual ℝ E) : Module.Dual ℝ E) ∈
          subdifferential
            (fun y : E ↦ support_function (wolfe_example_support_set γ) (toDualMap ℝ E y)) x := by
      -- Part (a) identifies the real-valued Wolfe example with the same support function.
      simpa [wolfe_example_function_eq_support_function γ hγ] using hz
    have hfenchel :=
      (source0_pairing_eq_add_conjugate_iff_mem_subdifferential
        (fun y : E ↦ support_function (wolfe_example_support_set γ) (toDualMap ℝ E y))
        hne_bot x (((toDualMap ℝ E z : StrongDual ℝ E) : Module.Dual ℝ E))).2 hz_support
    by_cases hzC : z ∈ wolfe_example_support_set γ
    · refine ⟨hzC, ?_⟩
      -- On `C`, the indicator term vanishes, so Fenchel--Young equality becomes the argmax equation.
      have hindicator :
          extendedIndicator (wolfe_example_support_set γ) z = 0 := by
        simp [extendedIndicator, hzC]
      rw [wolfe_example_support_function_conjugate_eq_indicator γ hγ z, hindicator, add_zero] at hfenchel
      calc
        (((toDualMap ℝ E x) z : ℝ) : EReal)
            = (((toDualMap ℝ E z) x : ℝ) : EReal) := by
              symm
              exact wolfe_example_pairing_comm x z
        _ = support_function (wolfe_example_support_set γ) (toDualMap ℝ E x) := hfenchel
    · -- Outside `C`, the indicator is `⊤`, which cannot match the finite pairing on the left.
      have hindicator :
          extendedIndicator (wolfe_example_support_set γ) z = ⊤ := by
        simp [extendedIndicator, hzC]
      rw [wolfe_example_support_function_conjugate_eq_indicator γ hγ z, hindicator] at hfenchel
      have htop :
          support_function (wolfe_example_support_set γ) (toDualMap ℝ E x) + ⊤ = ⊤ :=
        EReal.add_top_of_ne_bot (hne_bot x)
      rw [htop] at hfenchel
      exfalso
      simp at hfenchel
  · rintro ⟨hzC, hpair⟩
    rw [mem_innerProductSubdifferentialAt_iff, subdifferentialAt, mem_strongDualSubdifferential]
    have hfenchel :
        (((toDualMap ℝ E z) x : ℝ) : EReal) =
          support_function (wolfe_example_support_set γ) (toDualMap ℝ E x) +
            conjugate_function
              (fun y : E ↦ support_function (wolfe_example_support_set γ) (toDualMap ℝ E y))
              (((toDualMap ℝ E z : StrongDual ℝ E) : Module.Dual ℝ E)) := by
      -- Membership in `C` turns the conjugate back into `0`, so the given support-value equality
      -- is exactly Fenchel--Young equality.
      have hindicator :
          extendedIndicator (wolfe_example_support_set γ) z = 0 := by
        simp [extendedIndicator, hzC]
      rw [wolfe_example_support_function_conjugate_eq_indicator γ hγ z, hindicator, add_zero]
      calc
        (((toDualMap ℝ E z) x : ℝ) : EReal)
            = (((toDualMap ℝ E x) z : ℝ) : EReal) := wolfe_example_pairing_comm x z
        _ = support_function (wolfe_example_support_set γ) (toDualMap ℝ E x) := hpair
    have hz_support :
        ((toDualMap ℝ E z : StrongDual ℝ E) : Module.Dual ℝ E) ∈
          subdifferential
            (fun y : E ↦ support_function (wolfe_example_support_set γ) (toDualMap ℝ E y)) x :=
      (source0_pairing_eq_add_conjugate_iff_mem_subdifferential
        (fun y : E ↦ support_function (wolfe_example_support_set γ) (toDualMap ℝ E y))
        hne_bot x (((toDualMap ℝ E z : StrongDual ℝ E) : Module.Dual ℝ E))).1 hfenchel
    -- Return from the support-function model to the original real-valued Wolfe example.
    simpa [wolfe_example_function_eq_support_function γ hγ] using hz_support

-- Proof sketch: use part (1) to rewrite the function as the support function of
-- `wolfe_example_support_set γ`, then identify Euclidean subgradients of a support function with
-- argmax points. The origin case yields the full support set.
/- Lemma 8.5 (4): for `γ > 0`, the Euclidean/vector-side subdifferential of the Wolfe example
function at the origin is the support set `C`. -/
theorem source0_euclidean_subdifferentialAt_wolfe_example_function_at_zero
    (γ : ℝ) (hγ : 0 < γ) :
    innerProductSubdifferentialAt (wolfe_example_function γ) (0 : E) =
      wolfe_example_support_set γ := by
  ext z
  constructor
  · intro hz
    -- At the origin, every subgradient must lie in the support set by the Fenchel bridge.
    exact (source0_mem_euclideanSubdifferentialAt_wolfe_example_function_iff γ hγ (0 : E) z).1 hz |>.1
  · intro hzC
    have hsupport_zero :
        support_function (wolfe_example_support_set γ) (toDualMap ℝ E (0 : E)) = 0 := by
      -- Part (a) already computes the support value at the origin as the zero branch of `f`.
      have hzero :=
        congrArg (fun f : E → EReal => f (0 : E)) (wolfe_example_function_eq_support_function γ hγ)
      simpa [wolfe_example_function] using hzero.symm
    have hz_argmax :
        z ∈ wolfe_example_support_set γ ∧
          (((toDualMap ℝ E (0 : E)) z : ℝ) : EReal) =
            support_function (wolfe_example_support_set γ) (toDualMap ℝ E (0 : E)) := by
      refine ⟨hzC, ?_⟩
      simpa using hsupport_zero.symm
    -- Conversely, every point of `C` attains the zero support value at the origin.
    exact (source0_mem_euclideanSubdifferentialAt_wolfe_example_function_iff γ hγ (0 : E) z).2 hz_argmax

/- Helper for Lemma 8.5: if a support-set point attains the ellipsoidal support value on the
branch `|x₂| ≤ x₁`, then it is the normalized ellipsoidal boundary point. -/
theorem source0_euclidean_subdifferentialAt_wolfe_example_function_on_ellipsoidal_region
    (γ : ℝ) (hγ : 0 < γ) (x : E) (hx_region : |x 1| ≤ x 0) (hx0 : x 0 ≠ 0) :
    innerProductSubdifferentialAt (wolfe_example_function γ) x =
      {toLp 2 ![(x 0 / Real.sqrt (x 0 ^ 2 + γ * x 1 ^ 2)),
        ((γ * x 1) / Real.sqrt (x 0 ^ 2 + γ * x 1 ^ 2))]} := by
  have hx_ne : x ≠ 0 := by
    intro hx_zero
    apply hx0
    simpa [hx_zero]
  have hgreatest :=
    argmax_wolfe_support_set_on_ellipsoidal_region γ hγ x hx_region hx_ne
  have hsupport :
      support_function (wolfe_example_support_set γ) (toDualMap ℝ E x) =
        ((Real.sqrt (x 0 ^ 2 + γ * x 1 ^ 2) : ℝ) : EReal) := by
    exact support_function_eq_of_isGreatest_image _ _ hgreatest
  ext z
  constructor
  · intro hzsub
    -- Use the Fenchel bridge and then collapse the maximizer set with the equality-case lemma.
    rcases (source0_mem_euclideanSubdifferentialAt_wolfe_example_function_iff γ hγ x z).1 hzsub with
      ⟨hzC, hzpair⟩
    have hzpair_value :
        (((toDualMap ℝ E x) z : ℝ) : EReal) =
          ((Real.sqrt (x 0 ^ 2 + γ * x 1 ^ 2) : ℝ) : EReal) := by
      rw [hsupport] at hzpair
      exact hzpair
    have hz_eq :
        z = toLp 2 ![(x 0 / Real.sqrt (x 0 ^ 2 + γ * x 1 ^ 2)),
          ((γ * x 1) / Real.sqrt (x 0 ^ 2 + γ * x 1 ^ 2))] :=
      eq_normalized_ellipsoid_point_of_mem_support_set_of_pairing_eq
        γ hγ x z hx_region hx0 hzC hzpair_value
    simpa [Set.mem_singleton_iff] using hz_eq
  · intro hzsingle
    rcases Set.mem_singleton_iff.1 hzsingle with rfl
    -- Conversely, read the explicit maximizer back from the already-proved support-value theorem.
    have hmem_image :
        ((Real.sqrt (x 0 ^ 2 + γ * x 1 ^ 2) : ℝ) : EReal) ∈
          ((fun y : E ↦ (((toDualMap ℝ E x) y : ℝ) : EReal)) ''
            wolfe_example_support_set γ) := hgreatest.1
    rcases hmem_image with ⟨y, hyC, hyval⟩
    have hy_eq :
        y = toLp 2 ![(x 0 / Real.sqrt (x 0 ^ 2 + γ * x 1 ^ 2)),
          ((γ * x 1) / Real.sqrt (x 0 ^ 2 + γ * x 1 ^ 2))] :=
      eq_normalized_ellipsoid_point_of_mem_support_set_of_pairing_eq
        γ hγ x y hx_region hx0 hyC hyval
    refine (source0_mem_euclideanSubdifferentialAt_wolfe_example_function_iff γ hγ x _).2 ?_
    refine ⟨?_, ?_⟩
    · simpa [hy_eq] using hyC
    · rw [hsupport]
      simpa [hy_eq] using hyval

/- Helper for Lemma 8.5: fixing the first coordinate to the truncation boundary turns the support
set condition into the vertical interval constraint on the second coordinate. -/
theorem source0_euclidean_subdifferentialAt_wolfe_example_function_on_truncation_boundary
    (γ : ℝ) (hγ : 0 < γ) (x : E) (hx_region : x 0 < |x 1|) (hx1 : x 1 ≠ 0) :
    innerProductSubdifferentialAt (wolfe_example_function γ) x =
      {toLp 2 ![(1 / Real.sqrt (1 + γ)),
        ((γ * Real.sign (x 1)) / Real.sqrt (1 + γ))]} :=
by
  have hgreatest :=
    argmax_wolfe_support_set_on_truncation_boundary γ hγ x hx_region hx1
  have hsupport :
      support_function (wolfe_example_support_set γ) (toDualMap ℝ E x) =
        ((((x 0 + γ * |x 1|) / Real.sqrt (1 + γ) : ℝ) : ℝ) : EReal) := by
    exact support_function_eq_of_isGreatest_image _ _ hgreatest
  ext z
  constructor
  · intro hzsub
    -- The Fenchel bridge reduces the subgradient computation to the exposed-point argmax equation.
    rcases (source0_mem_euclideanSubdifferentialAt_wolfe_example_function_iff γ hγ x z).1 hzsub with
      ⟨hzC, hzpair⟩
    have hzpair_value :
        (((toDualMap ℝ E x) z : ℝ) : EReal) =
          ((((x 0 + γ * |x 1|) / Real.sqrt (1 + γ) : ℝ) : ℝ) : EReal) := by
      rw [hsupport] at hzpair
      exact hzpair
    have hz_eq :
        z = toLp 2 ![(1 / Real.sqrt (1 + γ)),
          ((γ * Real.sign (x 1)) / Real.sqrt (1 + γ))] :=
      eq_truncation_sign_point_of_mem_support_set_of_pairing_eq
        γ hγ x z hx_region hx1 hzC hzpair_value
    simpa [Set.mem_singleton_iff] using hz_eq
  · intro hzsingle
    rcases Set.mem_singleton_iff.1 hzsingle with rfl
    -- Conversely, recover the explicit maximizing witness from the already-proved support-value
    -- theorem and identify it by the same equality-case lemma.
    have hmem_image :
        ((((x 0 + γ * |x 1|) / Real.sqrt (1 + γ) : ℝ) : ℝ) : EReal) ∈
          ((fun y : E ↦ (((toDualMap ℝ E x) y : ℝ) : EReal)) ''
            wolfe_example_support_set γ) := hgreatest.1
    rcases hmem_image with ⟨y, hyC, hyval⟩
    have hy_eq :
        y = toLp 2 ![(1 / Real.sqrt (1 + γ)),
          ((γ * Real.sign (x 1)) / Real.sqrt (1 + γ))] :=
      eq_truncation_sign_point_of_mem_support_set_of_pairing_eq
        γ hγ x y hx_region hx1 hyC hyval
    refine (source0_mem_euclideanSubdifferentialAt_wolfe_example_function_iff γ hγ x _).2 ?_
    refine ⟨?_, ?_⟩
    · simpa [hy_eq] using hyC
    · rw [hsupport]
      simpa [hy_eq] using hyval

-- Proof sketch: on the negative `x₁`-axis, the active supporting points are exactly those on the
-- vertical truncation segment with first coordinate `1 / √(1 + γ)` and second coordinate between
-- `-γ / √(1 + γ)` and `γ / √(1 + γ)`.
/- Lemma 8.5 (7): for `γ > 0`, on the negative `x₁`-axis, the Euclidean subdifferential is the
vertical segment `{1 / √(1 + γ)} × [-γ / √(1 + γ), γ / √(1 + γ)]`. -/
theorem source0_euclidean_subdifferentialAt_wolfe_example_function_on_negative_axis
    (γ : ℝ) (hγ : 0 < γ) (x : E) (hx0 : x 0 < 0) (hx1 : x 1 = 0) :
    innerProductSubdifferentialAt (wolfe_example_function γ) x =
      {z : E |
        z 0 = 1 / Real.sqrt (1 + γ) ∧
          z 1 ∈ Set.Icc (-(γ / Real.sqrt (1 + γ))) (γ / Real.sqrt (1 + γ))} :=
by
  have hgreatest := argmax_wolfe_support_set_on_negative_axis γ hγ x hx0 hx1
  have hsupport :
      support_function (wolfe_example_support_set γ) (toDualMap ℝ E x) =
        (((x 0 / Real.sqrt (1 + γ) : ℝ) : EReal)) := by
    exact support_function_eq_of_isGreatest_image _ _ hgreatest
  ext z
  constructor
  · intro hzsub
    -- On the negative axis, the support value determines the first coordinate, and the support
    -- set itself determines the remaining interval.
    rcases (source0_mem_euclideanSubdifferentialAt_wolfe_example_function_iff γ hγ x z).1 hzsub with
      ⟨hzC, hzpair⟩
    have hzpair_value :
        (((toDualMap ℝ E x) z : ℝ) : EReal) =
          (((x 0 / Real.sqrt (1 + γ) : ℝ) : EReal)) := by
      rw [hsupport] at hzpair
      exact hzpair
    have hzpair_real : ((toDualMap ℝ E x) z : ℝ) = x 0 / Real.sqrt (1 + γ) := by
      exact_mod_cast hzpair_value
    have hz0_eq : z 0 = 1 / Real.sqrt (1 + γ) := by
      rw [wolfe_example_pairing_eq, hx1] at hzpair_real
      have hx0_ne : x 0 ≠ 0 := by
        linarith
      exact mul_left_cancel₀ hx0_ne (by
        simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hzpair_real)
    refine ⟨hz0_eq, ?_⟩
    exact (mem_wolfe_example_support_set_truncation_face_iff γ hγ hz0_eq).1 hzC
  · rintro ⟨hz0_eq, hz1_mem⟩
    -- Every point on the vertical truncation segment lies in `C` and attains the same support
    -- value because the second coordinate coefficient vanishes.
    have hzC : z ∈ wolfe_example_support_set γ := by
      exact (mem_wolfe_example_support_set_truncation_face_iff γ hγ hz0_eq).2 hz1_mem
    have hz_argmax :
        z ∈ wolfe_example_support_set γ ∧
          (((toDualMap ℝ E x) z : ℝ) : EReal) =
            support_function (wolfe_example_support_set γ) (toDualMap ℝ E x) := by
      refine ⟨hzC, ?_⟩
      rw [hsupport]
      exact_mod_cast (by
        rw [wolfe_example_pairing_eq, hx1, hz0_eq]
        ring :
          ((toDualMap ℝ E x) z : ℝ) = x 0 / Real.sqrt (1 + γ))
    exact (source0_mem_euclideanSubdifferentialAt_wolfe_example_function_iff γ hγ x z).2 hz_argmax

end
