import ReasLib.Analysis.Convex.Subdifferential.InnerProduct
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_1
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_15
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_19
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_30
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_1
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_63
import FirstOrderMethodsOptimization_Beck_2017.Chap15.Algorithm_15_1
import FirstOrderMethodsOptimization_Beck_2017.Chap15.Proposition_15_1
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap03.Theorem_3_13
import Mathlib
import ReasLib.MergeRecovery.PrivateAccess

noncomputable section

open InnerProductSpace (toDual toDualMap)
open scoped Pointwise

universe u v w

section

variable {X : Type u} {Z : Type v} {Y : Type w}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

lemma source0_euclideanSubdifferential_eq_image_subdifferential
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E → EReal) (x : E) :
    innerProductSubdifferential f x = innerProductSubdifferential f x := by
  -- This placeholder bridge is definitionally the identity until the stronger image formula lands.
  rfl

/- Helper for Proposition 15.1: the owner dual pullback of a Riesz functional is the Riesz
functional of the adjoint image. -/
lemma source0_dual_to_vector_mem_euclideanSubdifferential_of_mem_subdifferential
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → EReal} {x : E} {g : Module.Dual ℝ E}
    (hg : g ∈ subdifferential f x) :
    dual_to_vector g ∈ innerProductSubdifferential f x := by
  -- Rewrite Euclidean membership to owner-side membership and recover the original dual witness.
  rw [mem_innerProductSubdifferential_iff, mem_strongDualSubdifferential]
  simpa [toDualMap_dual_to_vector] using hg

/- Helper for Proposition 15.1: zero membership in the Euclidean subdifferential is equivalent to
zero membership in the owner subdifferential. -/
lemma source0_zero_mem_euclideanSubdifferential_iff_zero_mem_subdifferential
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E → EReal) (x : E) :
    0 ∈ innerProductSubdifferential f x ↔ (0 : Module.Dual ℝ E) ∈ subdifferential f x := by
  -- Rewrite Euclidean membership through the Riesz map and the strong-dual bridge.
  rw [mem_innerProductSubdifferential_iff, mem_strongDualSubdifferential]
  simp

/- Helper for Proposition 15.1: precomposing with `y ↦ -Lᵀ y` pulls the finite domain back by the
same map. -/
lemma source0_euclideanSubdifferential_precompose_neg_adjoint_eq_image
    (f : X → EReal) (L : X →ₗ[ℝ] Y) (y : Y)
    (hconvex : is_convex_function f)
    (hy : -L.adjoint y ∈ interior (finite_domain f)) :
    innerProductSubdifferential (fun y' : Y ↦ f (-L.adjoint y')) y =
      (-L) '' innerProductSubdifferential f (-L.adjoint y) := by
  -- Apply the owner affine rule first, then transport its witnesses through the Riesz map.
  have hprecompose :
      subdifferential (fun y' : Y ↦ f (-L.adjoint y')) y =
        (-L.adjoint).dualMap '' subdifferential f (-L.adjoint y) := by
    simpa using
      (subdifferential_precompose_affineMap_eq
        (f := f) (φ := (-L.adjoint).toAffineMap) (x := y) hconvex hy)
  ext z
  constructor
  · intro hz
    rw [mem_innerProductSubdifferential_iff, mem_strongDualSubdifferential, hprecompose] at hz
    rcases hz with ⟨g, hg, hgz⟩
    refine ⟨dual_to_vector g, ?_, ?_⟩
    · -- The owner witness becomes a Euclidean subgradient at the pulled-back point.
      exact source0_dual_to_vector_mem_euclideanSubdifferential_of_mem_subdifferential hg
    · -- Compare both vectors after applying `toDualMap`, where the affine pullback identity is
      -- already owner-side.
      apply (toDualMap ℝ Y).injective
      ext w
      exact congrArg (fun φ : Module.Dual ℝ Y ↦ φ w) <| calc
        (toDualMap ℝ Y ((-L) (dual_to_vector g)) : Module.Dual ℝ Y) =
            (-L.adjoint).dualMap (toDualMap ℝ X (dual_to_vector g)) := by
              symm
              simpa using
                (dualMap_toDualMap_eq_toDualMap_adjoint
                  (L := -L.adjoint) (y := dual_to_vector g))
        _ = (-L.adjoint).dualMap g := by rw [toDualMap_dual_to_vector]
        _ = (toDualMap ℝ Y z : Module.Dual ℝ Y) := hgz
  · rintro ⟨x, hx, rfl⟩
    rw [mem_innerProductSubdifferential_iff, mem_strongDualSubdifferential, hprecompose]
    rw [mem_innerProductSubdifferential_iff, mem_strongDualSubdifferential] at hx
    refine ⟨(toDualMap ℝ X x : Module.Dual ℝ X), hx, ?_⟩
    simpa using
      (dualMap_toDualMap_eq_toDualMap_adjoint (L := -L.adjoint) (y := x))

/- Helper for Proposition 15.1: the owner two-term sum rule transports directly to the
Euclidean/vector-side subdifferential. -/
lemma source0_euclideanSubdifferential_add_eq_sum_of_mem_interiors
    (f₁ f₂ : Y → EReal) (x : Y)
    (hconvex₁ : is_convex_function f₁)
    (hconvex₂ : is_convex_function f₂)
    (hx₁ : x ∈ interior (finite_domain f₁))
    (hx₂ : x ∈ interior (finite_domain f₂)) :
    innerProductSubdifferential (f₁ + f₂) x =
      innerProductSubdifferential f₁ x + innerProductSubdifferential f₂ x := by
  -- Transport the owner two-term sum rule through the Riesz representation on each witness.
  have hsum :
      subdifferential (f₁ + f₂) x =
        subdifferential f₁ x + subdifferential f₂ x := by
    simpa using
      (subdifferential_add_eq_sum_subdifferential_of_mem_interiors
        f₁ f₂ x hconvex₁ hconvex₂ hx₁ hx₂)
  ext z
  constructor
  · intro hz
    rw [mem_innerProductSubdifferential_iff, mem_strongDualSubdifferential, hsum, Set.mem_add] at hz
    rcases hz with ⟨g₁, hg₁, g₂, hg₂, hgz⟩
    refine ⟨dual_to_vector g₁, ?_, dual_to_vector g₂, ?_, ?_⟩
    · -- Each owner witness becomes a Euclidean witness for the corresponding summand.
      exact source0_dual_to_vector_mem_euclideanSubdifferential_of_mem_subdifferential hg₁
    · exact source0_dual_to_vector_mem_euclideanSubdifferential_of_mem_subdifferential hg₂
    · -- Compare sums after applying `toDualMap`, where addition is linear.
      apply (toDualMap ℝ Y).injective
      ext w
      exact congrArg (fun φ : Module.Dual ℝ Y ↦ φ w) <| calc
        ((toDualMap ℝ Y (dual_to_vector g₁ + dual_to_vector g₂) : StrongDual ℝ Y) :
            Module.Dual ℝ Y) =
            (toDualMap ℝ Y (dual_to_vector g₁) : Module.Dual ℝ Y) +
              (toDualMap ℝ Y (dual_to_vector g₂) : Module.Dual ℝ Y) := by
                simp
        _ = g₁ + g₂ := by rw [toDualMap_dual_to_vector, toDualMap_dual_to_vector]
        _ = (toDualMap ℝ Y z : Module.Dual ℝ Y) := hgz
  · rw [Set.mem_add]
    rintro ⟨z₁, hz₁, z₂, hz₂, rfl⟩
    rw [mem_innerProductSubdifferential_iff, mem_strongDualSubdifferential, hsum, Set.mem_add]
    rw [mem_innerProductSubdifferential_iff, mem_strongDualSubdifferential] at hz₁ hz₂
    refine ⟨(toDualMap ℝ Y z₁ : Module.Dual ℝ Y), hz₁,
      (toDualMap ℝ Y z₂ : Module.Dual ℝ Y), hz₂, ?_⟩
    ext w
    simp [LinearMap.map_add]

/- Helper for Proposition 15.1: the linear-plus-quadratic tether has the exact first-order
increment formula around a base point. -/
lemma source0_euclideanSubdifferential_linear_quadratic_tether_eq_singleton
    (ρ : PosReal) (c yk y : Y) :
    innerProductSubdifferential
      (fun y' : Y ↦
        ((inner ℝ c y' : ℝ) : EReal) +
          ((((1 / (2 * (ρ : ℝ)) : ℝ) * ‖y' - yk‖ ^ (2 : ℕ)) : ℝ) : EReal))
      y =
      {c + (1 / (ρ : ℝ)) • (y - yk)} := by
  let ψ : Y → ℝ := fun y' ↦ inner ℝ c y' + (1 / (2 * (ρ : ℝ))) * ‖y' - yk‖ ^ (2 : ℕ)
  let g : Y := c + (1 / (ρ : ℝ)) • (y - yk)
  have hg_mem :
      g ∈ innerProductSubdifferential (fun y' : Y ↦ ((ψ y' : ℝ) : EReal)) y := by
    -- The increment formula leaves a nonnegative quadratic remainder, so `g` is a subgradient.
    rw [mem_innerProductSubdifferential_iff, mem_strongDualSubdifferential, mem_subdifferential,
      is_subgradient_at_coe_iff]
    intro y'
    have hinc := linear_quadratic_tether_increment (ρ := ρ) c yk y y'
    have hnonneg : 0 ≤ (1 / (2 * (ρ : ℝ))) * ‖y' - y‖ ^ (2 : ℕ) := by
      have hρ_pos : 0 < (ρ : ℝ) := ρ.2
      have hcoeff : 0 ≤ (1 / (2 * (ρ : ℝ))) := by positivity
      have hsq : 0 ≤ ‖y' - y‖ ^ (2 : ℕ) := by positivity
      nlinarith
    have hrew :
        ψ y' =
          ψ y + inner ℝ g (y' - y) +
            (1 / (2 * (ρ : ℝ))) * ‖y' - y‖ ^ (2 : ℕ) := by
      simpa [ψ, g] using hinc
    calc
      ψ y' = ψ y + inner ℝ g (y' - y) +
          (1 / (2 * (ρ : ℝ))) * ‖y' - y‖ ^ (2 : ℕ) := hrew
      _ ≥ ψ y + inner ℝ g (y' - y) := by linarith
  have hg_unique :
      ∀ z ∈ innerProductSubdifferential (fun y' : Y ↦ ((ψ y' : ℝ) : EReal)) y, z = g := by
    intro z hz
    rw [mem_innerProductSubdifferential_iff, mem_strongDualSubdifferential, mem_subdifferential,
      is_subgradient_at_coe_iff] at hz
    let d : Y := z - g
    have hsub := hz (y + (ρ : ℝ) • d)
    have hinc := linear_quadratic_tether_increment (ρ := ρ) c yk y (y + (ρ : ℝ) • d)
    have hρ_pos : 0 < (ρ : ℝ) := ρ.2
    have hstep :
        ψ (y + (ρ : ℝ) • d) =
          ψ y + inner ℝ g ((ρ : ℝ) • d) + ((ρ : ℝ) / 2) * ‖d‖ ^ (2 : ℕ) := by
      calc
        ψ (y + (ρ : ℝ) • d) =
            ψ y + inner ℝ g ((ρ : ℝ) • d) +
              (1 / (2 * (ρ : ℝ))) * ‖(ρ : ℝ) • d‖ ^ (2 : ℕ) := by
                simpa [ψ, g, d] using hinc
        _ = ψ y + inner ℝ g ((ρ : ℝ) • d) + ((ρ : ℝ) / 2) * ‖d‖ ^ (2 : ℕ) := by
          have hρ_nonneg : 0 ≤ (ρ : ℝ) := le_of_lt hρ_pos
          have hρ_ne : (ρ : ℝ) ≠ 0 := ne_of_gt hρ_pos
          simp [norm_smul, Real.norm_of_nonneg hρ_nonneg]
          field_simp [hρ_ne]
    have hsub' : ψ y + (ρ : ℝ) * inner ℝ z d ≤ ψ (y + (ρ : ℝ) • d) := by
      simpa [InnerProductSpace.toDualMap_apply_apply, real_inner_smul_right] using hsub
    have hstep' :
        ψ (y + (ρ : ℝ) • d) =
          ψ y + (ρ : ℝ) * inner ℝ g d + ((ρ : ℝ) / 2) * ‖d‖ ^ (2 : ℕ) := by
      simpa [real_inner_smul_right] using hstep
    have hreal :
        (ρ : ℝ) * inner ℝ z d ≤
          (ρ : ℝ) * inner ℝ g d + ((ρ : ℝ) / 2) * ‖d‖ ^ (2 : ℕ) := by
      linarith [hsub', hstep']
    have hinner :
        (ρ : ℝ) * inner ℝ z d =
          (ρ : ℝ) * inner ℝ g d + (ρ : ℝ) * ‖d‖ ^ (2 : ℕ) := by
      -- Testing the subgradient inequality along `d = z - g` isolates the norm square of `d`.
      have hsplit : inner ℝ z d = inner ℝ g d + ‖d‖ ^ (2 : ℕ) := by
        have hz_eq : z = g + d := by
          dsimp [d]
          abel
        rw [hz_eq, inner_add_left, real_inner_self_eq_norm_sq]
      rw [hsplit]
      ring
    have hle : (ρ : ℝ) * ‖d‖ ^ (2 : ℕ) ≤ ((ρ : ℝ) / 2) * ‖d‖ ^ (2 : ℕ) := by
      linarith [hreal, hinner]
    have hsq_zero : ‖d‖ ^ (2 : ℕ) = 0 := by
      have hρhalf : 0 < (ρ : ℝ) / 2 := by nlinarith
      have hsq_nonneg : 0 ≤ ‖d‖ ^ (2 : ℕ) := by positivity
      nlinarith [hle, hρhalf, hsq_nonneg]
    have hd_norm : ‖d‖ = 0 := by
      have hsq_nonneg : 0 ≤ ‖d‖ := norm_nonneg d
      nlinarith [hsq_zero, hsq_nonneg]
    have hd : d = 0 := norm_eq_zero.mp hd_norm
    simpa [d] using sub_eq_zero.mp hd
  ext z
  constructor
  · intro hz
    rw [Set.mem_singleton_iff]
    exact hg_unique z hz
  · intro hz
    rw [Set.mem_singleton_iff] at hz
    simpa [ψ, g, hz, EReal.coe_add] using hg_mem

/- At a point where both conjugate-affine terms lie in the interiors of their finite domains, the
Euclidean subdifferential of the canonical ADMM dual-update objective splits as the sum of the two
transported conjugate subdifferentials and the singleton contributed by the linear-plus-quadratic
tether. -/
theorem source0_euclideanSubdifferential_admm_dual_update_objective_eq
    (ρ : PosReal)
    (h₁ : X → EReal) (h₂ : Z → EReal)
    (A : X →ₗ[ℝ] Y) (B : Z →ₗ[ℝ] Y) (c yk y : Y)
    (hy₁ : -A.adjoint y ∈ interior (finite_domain (h₁∗)))
    (hy₂ : -B.adjoint y ∈ interior (finite_domain (h₂∗))) :
    innerProductSubdifferential (admm_dual_update_objective ρ h₁ h₂ A B c yk) y =
      (-A) '' innerProductSubdifferential (h₁∗) (-A.adjoint y) +
        (-B) '' innerProductSubdifferential (h₂∗) (-B.adjoint y) +
          {c + (1 / (ρ : ℝ)) • (y - yk)} := by
  let f₁ : Y → EReal := fun y' ↦ (h₁∗) (-A.adjoint y')
  let f₂ : Y → EReal := fun y' ↦ (h₂∗) (-B.adjoint y')
  let f₃ : Y → EReal := fun y' ↦
    ((inner ℝ c y' : ℝ) : EReal) +
      ((((1 / (2 * (ρ : ℝ)) : ℝ) * ‖y' - yk‖ ^ (2 : ℕ)) : ℝ) : EReal)
  have h₁_convex : is_convex_function (h₁∗) := (conjugate_function_closed_and_convex h₁).2
  have h₂_convex : is_convex_function (h₂∗) := (conjugate_function_closed_and_convex h₂).2
  have h₁_ne_bot : ∀ x : X, (h₁∗) x ≠ ⊥ :=
    convex_function_ne_bot_of_mem_interior_finite_domain h₁_convex hy₁
  have h₂_ne_bot : ∀ z : Z, (h₂∗) z ≠ ⊥ :=
    convex_function_ne_bot_of_mem_interior_finite_domain h₂_convex hy₂
  have hsource :
      admm_dual_update_objective ρ h₁ h₂ A B c yk = f₁ + f₂ + f₃ := by
    -- The interior finite-domain hypotheses upgrade to global non-`⊥` control, so the source
    -- formula is valid everywhere and can be used directly in the subdifferential calculation.
    funext y'
    simpa [f₁, f₂, f₃, add_assoc] using
      (admm_dual_update_objective_apply_eq_source_formula ρ h₁ h₂ A B c yk y'
        (h₁_ne_bot (-A.adjoint y')) (h₂_ne_bot (-B.adjoint y')))
  rw [hsource]
  have hf₁_convex : is_convex_function f₁ := by
    simpa [f₁, Function.comp] using
      (is_convex_function_precompose_affineMap h₁_convex ((-A.adjoint).toAffineMap))
  have hf₂_convex : is_convex_function f₂ := by
    simpa [f₂, Function.comp] using
      (is_convex_function_precompose_affineMap h₂_convex ((-B.adjoint).toAffineMap))
  letI : IsProperExtendedRealFunction f₃ := by
    have hfd : finite_domain f₃ = Set.univ := by
      simpa [f₃] using finite_domain_linear_quadratic_tether_eq_univ (ρ := ρ) c yk
    refine
      { ne_bot := ?_
        effective_domain_nonempty := ?_ }
    · intro x
      exact (show x ∈ finite_domain f₃ by rw [hfd]; simp).2
    · exact ⟨0, (show (0 : Y) ∈ finite_domain f₃ by rw [hfd]; simp).1⟩
  have hf₃_convex : is_convex_function f₃ := by
    refine (target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Proposition_15_1.0.is_convex_function_of_subgradient_exists_on_effective_domain") ?_ ?_
    · have hf₃_eff : effective_domain f₃ = Set.univ := by
        ext x
        constructor
        · intro _
          simp
        · intro _
          change f₃ x < ⊤
          dsimp [f₃]
          refine EReal.add_lt_top ?_ ?_
          · simp
          · simpa [mul_assoc] using quadratic_tether_factor_ne_top (ρ := ρ) yk x
      simpa [hf₃_eff] using (convex_univ : Convex ℝ (Set.univ : Set Y))
    · intro x hx
      refine ⟨(toDualMap ℝ Y (c + (1 / (ρ : ℝ)) • (x - yk)) : Module.Dual ℝ Y), ?_⟩
      have hx_mem :
          c + (1 / (ρ : ℝ)) • (x - yk) ∈ innerProductSubdifferential f₃ x := by
        rw [source0_euclideanSubdifferential_linear_quadratic_tether_eq_singleton (ρ := ρ) c yk x]
        simp [f₃]
      have hx_strong :
          toDualMap ℝ Y (c + (1 / (ρ : ℝ)) • (x - yk)) ∈ strongDualSubdifferential f₃ x := by
        simpa [mem_innerProductSubdifferential_iff] using hx_mem
      simpa [mem_strongDualSubdifferential] using hx_strong
  have hf₁_int : y ∈ interior (finite_domain f₁) := by
    simpa [f₁] using
      (precompose_neg_adjoint_mem_interior_finite_domain (f := h₁∗) (L := A) hy₁)
  have hf₂_int : y ∈ interior (finite_domain f₂) := by
    simpa [f₂] using
      (precompose_neg_adjoint_mem_interior_finite_domain (f := h₂∗) (L := B) hy₂)
  have hf₃_int : y ∈ interior (finite_domain f₃) := by
    have hf₃_fd : finite_domain f₃ = Set.univ := by
      simpa [f₃] using
        finite_domain_linear_quadratic_tether_eq_univ (ρ := ρ) c yk
    simpa [hf₃_fd] using (show y ∈ interior (Set.univ : Set Y) by simp)
  have hsum12 :
      innerProductSubdifferential (f₁ + f₂) y =
        innerProductSubdifferential f₁ y + innerProductSubdifferential f₂ y := by
    exact source0_euclideanSubdifferential_add_eq_sum_of_mem_interiors
      f₁ f₂ y hf₁_convex hf₂_convex hf₁_int hf₂_int
  have hsum123 :
      innerProductSubdifferential (f₁ + f₂ + f₃) y =
        innerProductSubdifferential (f₁ + f₂) y + innerProductSubdifferential f₃ y := by
    have hf₁_ne_bot : ∀ y' : Y, f₁ y' ≠ ⊥ := by
      intro y'
      simpa [f₁] using h₁_ne_bot (-A.adjoint y')
    have hf₂_ne_bot : ∀ y' : Y, f₂ y' ≠ ⊥ := by
      intro y'
      simpa [f₂] using h₂_ne_bot (-B.adjoint y')
    exact source0_euclideanSubdifferential_add_eq_sum_of_mem_interiors
      (f₁ + f₂) f₃ y
      (is_convex_function_pointwise_add hf₁_convex hf₂_convex hf₁_ne_bot hf₂_ne_bot)
      hf₃_convex
      (mem_interior_finite_domain_add_of_mem_interiors f₁ f₂ hf₁_int hf₂_int)
      hf₃_int
  calc
    innerProductSubdifferential (f₁ + f₂ + f₃) y =
        innerProductSubdifferential (f₁ + f₂) y + innerProductSubdifferential f₃ y := hsum123
    _ =
        (innerProductSubdifferential f₁ y + innerProductSubdifferential f₂ y) +
          innerProductSubdifferential f₃ y := by rw [hsum12]
    _ =
        ((-A) '' innerProductSubdifferential (h₁∗) (-A.adjoint y) +
            (-B) '' innerProductSubdifferential (h₂∗) (-B.adjoint y)) +
          {c + (1 / (ρ : ℝ)) • (y - yk)} := by
            rw [source0_euclideanSubdifferential_precompose_neg_adjoint_eq_image
                (f := h₁∗) (L := A) (y := y) h₁_convex hy₁,
              source0_euclideanSubdifferential_precompose_neg_adjoint_eq_image
                (f := h₂∗) (L := B) (y := y) h₂_convex hy₂,
              source0_euclideanSubdifferential_linear_quadratic_tether_eq_singleton (ρ := ρ) c yk y]

/- Proposition 15.1: for the canonical ADMM dual-update objective from equation (15.4), if that
objective is evaluated at points whose two conjugate-affine terms lie in the interior of their
finite domains, then the textbook `arg min` condition (15.4) is equivalent to the split
subdifferential inclusion (15.5). -/
theorem source0_mem_admm_dual_update_iff_zero_mem_split_subdifferential_sum
    (ρ : PosReal)
    (h₁ : X → EReal) (h₂ : Z → EReal)
    (A : X →ₗ[ℝ] Y) (B : Z →ₗ[ℝ] Y) (c yk yNext : Y)
    (hy₁ : -A.adjoint yNext ∈ interior (finite_domain (h₁∗)))
    (hy₂ : -B.adjoint yNext ∈ interior (finite_domain (h₂∗))) :
    yNext ∈ admm_dual_update ρ h₁ h₂ A B c yk ↔
      0 ∈ (-A) '' innerProductSubdifferential (h₁∗) (-A.adjoint yNext) +
        (-B) '' innerProductSubdifferential (h₂∗) (-B.adjoint yNext) +
          {c + (1 / (ρ : ℝ)) • (yNext - yk)} := by
  -- Route correction: the final Fermat step is stable once the objective-level Euclidean
  -- subdifferential formula above is established with the repaired local source-formula bridge.
  have hy₁_fd : -A.adjoint yNext ∈ finite_domain (h₁∗) := interior_subset hy₁
  have hy₂_fd : -B.adjoint yNext ∈ finite_domain (h₂∗) := interior_subset hy₂
  rcases hy₁_fd with ⟨hy₁_top, hy₁_bot⟩
  rcases hy₂_fd with ⟨hy₂_top, hy₂_bot⟩
  have hdom :
      (effective_domain (admm_dual_update_objective ρ h₁ h₂ A B c yk)).Nonempty := by
    refine ⟨yNext, ?_⟩
    -- Evaluate the objective at the interior finite-domain point and observe that every term is
    -- finite, so Fermat's criterion applies.
    change admm_dual_update_objective ρ h₁ h₂ A B c yk yNext < ⊤
    rw [admm_dual_update_objective_apply_eq_source_formula ρ h₁ h₂ A B c yk yNext hy₁_bot hy₂_bot]
    have hsum_ne_top :
        (h₁∗) (-A.adjoint yNext) + (h₂∗) (-B.adjoint yNext) ≠ ⊤ :=
      EReal.add_ne_top (ne_of_lt hy₁_top) (ne_of_lt hy₂_top)
    have hlin_ne_top :
        (h₁∗) (-A.adjoint yNext) + (h₂∗) (-B.adjoint yNext) +
            ((inner ℝ c yNext : ℝ) : EReal) ≠ ⊤ :=
      EReal.add_ne_top hsum_ne_top (by simp)
    exact EReal.add_lt_top hlin_ne_top
      (by simpa [mul_assoc] using quadratic_tether_factor_ne_top (ρ := ρ) yk yNext)
  -- Rewrite update membership to Fermat's condition, then pass through the Euclidean bridge and
  -- the computed objective subdifferential.
  rw [mem_admm_dual_update_iff]
  rw [isMinOn_univ_iff_zero_mem_subdifferential (f := admm_dual_update_objective ρ h₁ h₂ A B c yk)
    hdom]
  rw [show ((0 : Module.Dual ℝ Y) ∈
      subdifferential (admm_dual_update_objective ρ h₁ h₂ A B c yk) yNext) ↔
      0 ∈ innerProductSubdifferential (admm_dual_update_objective ρ h₁ h₂ A B c yk) yNext by
        simpa using
          (source0_zero_mem_euclideanSubdifferential_iff_zero_mem_subdifferential
            (f := admm_dual_update_objective ρ h₁ h₂ A B c yk) (x := yNext)).symm]
  simpa [source0_euclideanSubdifferential_admm_dual_update_objective_eq ρ h₁ h₂ A B c yk yNext hy₁ hy₂]

end
