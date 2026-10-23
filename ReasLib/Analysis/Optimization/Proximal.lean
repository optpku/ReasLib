module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Euclidean.Triangle
public import Mathlib.Data.EReal.Inv
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import ReasLib.Order.Minimizer
public import ReasLib.Topology.Semicontinuity.EReal
public import ReasLib.Analysis.Optimization.Coercive
public import ReasLib.Analysis.Normed.Projection
public import ReasLib.Analysis.Convex.ExtendedIndicator
public import ReasLib.Analysis.Convex.SubdifferentialExistence
public import ReasLib.Analysis.Convex.EuclideanSubdifferential
public import ReasLib.Analysis.InnerProductSpace.Quadratic

@[expose] public section

universe u

noncomputable section

variable {E : Type u} [NormedAddCommGroup E]

/-- The proximal objective at `x` is the function `u ↦ f u + (1 / 2) * ‖u - x‖^2`. -/
public def proximal_objective (f : E → EReal) (x : E) : E → EReal :=
  fun u ↦ f u + ((((1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ)) : ℝ) : EReal)

/-- Evaluating the proximal objective at `u` expands to `f u + (1 / 2) ‖u - x‖²`. -/
@[simp] public theorem proximal_objective_apply (f : E → EReal) (x u : E) :
    proximal_objective f x u = f u + ((((1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ)) : ℝ) : EReal) :=
  rfl

/-- The proximal mapping of `f` at `x` is the set of global minimizers of the proximal objective
`u ↦ f u + (1 / 2) * ‖u - x‖^2`. -/
public def prox (f : E → EReal) (x : E) : Set E :=
  unconstrained_problem_solutions (proximal_objective f x)

notation "prox[" f "]" => prox f

/-- A point `u` belongs to `prox[f] x` exactly when it globally minimizes the proximal objective at
`x`. -/
@[simp] public theorem mem_proximal_mapping_iff {f : E → EReal} {x u : E} :
    u ∈ prox[f] x ↔ IsMinOn (proximal_objective f x) Set.univ u :=
  mem_unconstrained_problem_solutions_iff

-- Proof sketch: unfold `prox[extendedIndicator C] x` and `extendedIndicator`. On `C`, the
-- proximal objective reduces to `(1 / 2) ‖y - x‖^2`, while outside `C` it is `⊤`, so its
-- minimizers are exactly the minimizers of `y ↦ ‖y - x‖^2` on `C`. Because `t ↦ t^2` is strictly
-- increasing on `[0, ∞)`, these are the same as the minimizers of `y ↦ ‖y - x‖` on `C`, namely
-- the points of `P[C] x`.
/-- For a nonempty set `C`, the proximal mapping of the indicator function `δ_C`
coincides with the set-valued projection mapping `P_C`. -/
theorem prox_extendedIndicator_eq_projection_mapping (C : Set E) (hC : C.Nonempty) (x : E) :
    prox[extendedIndicator C] x = P[C] x := by
  ext y
  rw [mem_proximal_mapping_iff, mem_projection_mapping_iff, isMinOn_univ_iff]
  constructor
  · intro hy
    rcases hC with ⟨z, hz⟩
    have hyC : y ∈ C := by
      by_contra hyC
      have hyz : proximal_objective (extendedIndicator C) x y ≤
          proximal_objective (extendedIndicator C) x z := hy z
      have hytop : proximal_objective (extendedIndicator C) x y = ⊤ := by
        calc
          proximal_objective (extendedIndicator C) x y =
              (⊤ : EReal) + (((((1 / 2 : ℝ) * ‖y - x‖ ^ (2 : ℕ)) : ℝ)) : EReal) := by
                simp [proximal_objective, extendedIndicator, hyC]
          _ = ⊤ := EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)
      have hzcoe : proximal_objective (extendedIndicator C) x z =
          ((((1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
        simp [proximal_objective, extendedIndicator, hz]
      rw [hytop, hzcoe] at hyz
      have hnot : ¬ ((⊤ : EReal) ≤ ((((1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ)) : ℝ) : EReal)) := by
        simpa [top_le_iff] using
          (EReal.coe_ne_top (((1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ))))
      exact (hnot hyz).elim
    refine ⟨hyC, ?_⟩
    rw [isMinOn_iff]
    intro v hv
    have hyv :
        proximal_objective (extendedIndicator C) x y ≤
          proximal_objective (extendedIndicator C) x v :=
      hy v
    have hyv' : ((((1 / 2 : ℝ) * ‖y - x‖ ^ (2 : ℕ)) : ℝ) : EReal) ≤
        ((((1 / 2 : ℝ) * ‖v - x‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
      simpa [proximal_objective, extendedIndicator, hyC, hv] using hyv
    have hyv'' : (1 / 2 : ℝ) * ‖y - x‖ ^ (2 : ℕ) ≤ (1 / 2 : ℝ) * ‖v - x‖ ^ (2 : ℕ) := by
      exact_mod_cast hyv'
    have hsq : ‖y - x‖ ^ (2 : ℕ) ≤ ‖v - x‖ ^ (2 : ℕ) := by
      exact le_of_mul_le_mul_left hyv'' (by norm_num)
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  · rintro ⟨hyC, hy⟩
    rw [isMinOn_iff] at hy
    intro v
    by_cases hv : v ∈ C
    · have hyv : ‖y - x‖ ≤ ‖v - x‖ := hy v hv
      have hsq : ‖y - x‖ ^ (2 : ℕ) ≤ ‖v - x‖ ^ (2 : ℕ) := by
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hyv
      have hscale : (1 / 2 : ℝ) * ‖y - x‖ ^ (2 : ℕ) ≤ (1 / 2 : ℝ) * ‖v - x‖ ^ (2 : ℕ) := by
        exact mul_le_mul_of_nonneg_left hsq (by norm_num)
      have hscale' : ((((1 / 2 : ℝ) * ‖y - x‖ ^ (2 : ℕ)) : ℝ) : EReal) ≤
          ((((1 / 2 : ℝ) * ‖v - x‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
        exact_mod_cast hscale
      simpa [proximal_objective, extendedIndicator, hyC, hv] using hscale'
    · have hvtop : proximal_objective (extendedIndicator C) x v = ⊤ := by
        calc
          proximal_objective (extendedIndicator C) x v =
              (⊤ : EReal) + (((((1 / 2 : ℝ) * ‖v - x‖ ^ (2 : ℕ)) : ℝ)) : EReal) := by
                simp [proximal_objective, extendedIndicator, hv]
          _ = ⊤ := EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)
      rw [hvtop]
      exact le_top


/-- If two proximal objectives differ by multiplication by a positive scalar and addition of a
finite real constant, then they have the same proximal mapping. -/
public theorem prox_eq_of_proximal_objective_eq_pos_mul_add_const
    {f g : E → EReal} {x y : E} {a c : ℝ} (ha : 0 < a)
    (hobj : ∀ u : E,
      proximal_objective f x u =
        ((a : ℝ) : EReal) * proximal_objective g y u + (c : EReal)) :
    prox[f] x = prox[g] y := by
  have hscale_pos : 0 < ((a : ℝ) : EReal) := by
    exact_mod_cast ha
  have hscale_top : ((a : ℝ) : EReal) ≠ ⊤ := EReal.coe_ne_top _
  have hscale_bot : ((a : ℝ) : EReal) ≠ ⊥ := EReal.coe_ne_bot _
  have hscale_zero : ((a : ℝ) : EReal) ≠ 0 := by
    exact_mod_cast ha.ne'
  ext u
  rw [mem_proximal_mapping_iff, mem_proximal_mapping_iff, isMinOn_univ_iff, isMinOn_univ_iff]
  constructor
  · intro hu v
    have huv := hu v
    rw [hobj u, hobj v] at huv
    have huv' :
        (((a : ℝ) : EReal) * proximal_objective g y u) ≤
          (((a : ℝ) : EReal) * proximal_objective g y v) :=
      ((EReal.addLECancellable_coe c).add_le_add_iff_right).mp huv
    have huv'' :
        ((((a : ℝ) : EReal) * proximal_objective g y u) / ((a : ℝ) : EReal)) ≤
          ((((a : ℝ) : EReal) * proximal_objective g y v) / ((a : ℝ) : EReal)) :=
      EReal.monotone_div_right_of_nonneg hscale_pos.le huv'
    rw [mul_comm (((a : ℝ) : EReal)) (proximal_objective g y u),
      mul_comm (((a : ℝ) : EReal)) (proximal_objective g y v)] at huv''
    rw [← EReal.mul_div_right, ← EReal.mul_div_right,
      EReal.div_mul_cancel hscale_bot hscale_top hscale_zero,
      EReal.div_mul_cancel hscale_bot hscale_top hscale_zero] at huv''
    exact huv''
  · intro hu v
    have huv' :
        (((a : ℝ) : EReal) * proximal_objective g y u) ≤
          (((a : ℝ) : EReal) * proximal_objective g y v) :=
      mul_le_mul_of_nonneg_left (hu v) hscale_pos.le
    have huv := ((EReal.addLECancellable_coe c).add_le_add_iff_right).mpr huv'
    calc
      proximal_objective f x u = (((a : ℝ) : EReal) * proximal_objective g y u) + (c : EReal) :=
        hobj u
      _ ≤ (((a : ℝ) : EReal) * proximal_objective g y v) + (c : EReal) := huv
      _ = proximal_objective f x v := (hobj v).symm

/-- Adding a finite real constant to an extended-real-valued objective does not change its
proximal mapping. -/
@[simp] public theorem prox_add_const (f : E → EReal) (c : ℝ) :
    prox[fun y : E ↦ f y + (c : EReal)] = prox[f] := by
  funext x
  have hobjective (u : E) :
      proximal_objective (fun y : E ↦ f y + (c : EReal)) x u =
        ((1 : ℝ) : EReal) * proximal_objective f x u + (c : EReal) := by
    simp [proximal_objective, add_assoc, add_left_comm, add_comm]
  simpa using prox_eq_of_proximal_objective_eq_pos_mul_add_const zero_lt_one hobjective

/-- If `f` is lower semicontinuous, then its proximal objective at `x` is lower semicontinuous. -/
public theorem lowerSemicontinuous_proximal_objective
    {f : E → EReal} (hf_closed : LowerSemicontinuous f) (x : E) :
    LowerSemicontinuous (proximal_objective f x) := by
  have hpenalty_closed : LowerSemicontinuous
      (fun u : E ↦ ((((1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ)) : ℝ) : EReal)) :=
    continuous_real_isClosed (by fun_prop)
  simpa only [proximal_objective_apply] using
    hf_closed.add' hpenalty_closed <| fun u ↦
      EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))

section

variable [ProperSpace E]

/-- On a proper normed additive commutative group, the proximal set at `x` is nonempty if
`f` is lower semicontinuous and its proximal objective at `x` is coercive. -/
public theorem prox_nonempty_of_closed_and_proximal_objective_coercive
    (f : E → EReal) (hf_closed : LowerSemicontinuous f) (x : E)
    (hcoercive : IsCoerciveExtendedRealFunction (proximal_objective f x)) :
    (prox[f] x).Nonempty := by
  rcases attains_min_on_closed_set_of_coercive (proximal_objective f x)
      (lowerSemicontinuous_proximal_objective hf_closed x) hcoercive isClosed_univ
      (by simpa using hcoercive.effective_domain_nonempty) with ⟨u, -, hu⟩
  refine ⟨u, ?_⟩
  simpa [mem_proximal_mapping_iff] using hu

end

section

variable [NormedSpace ℝ E]

/-- Precomposition by an invertible scalar dilation followed by translation transports the
proximal mapping by the inverse affine map, with the objective scaled by the scalar's square. -/
public theorem proximal_mapping_scaling_translation
    (g : E → EReal) (lam : ℝ) (hlam : lam ≠ 0) (a x : E) :
    prox[fun y ↦ g (lam • y + a)] x =
      (fun z ↦ lam⁻¹ • (z - a)) ''
        prox[((lam ^ 2 : ℝ) : EReal) • g] (lam • x + a) := by
  let f : E → EReal := fun y ↦ g (lam • y + a)
  let s : EReal := ((lam ^ 2 : ℝ) : EReal)
  let g' : E → EReal := s • g
  let S : E → E := fun u ↦ lam • u + a
  let T : E → E := fun z ↦ lam⁻¹ • (z - a)
  have hs_nonneg : 0 ≤ s := by
    change (0 : EReal) ≤ ((lam ^ 2 : ℝ) : EReal)
    exact_mod_cast sq_nonneg lam
  have hs_top : s ≠ ⊤ := EReal.coe_ne_top _
  have hs_bot : s ≠ ⊥ := EReal.coe_ne_bot _
  have hs_zero : s ≠ 0 := by
    simpa [s] using (show (lam ^ 2 : ℝ) ≠ 0 from pow_ne_zero 2 hlam)
  have hST (z : E) : S (T z) = z := by
    calc
      S (T z) = lam • (lam⁻¹ • (z - a)) + a := rfl
      _ = (z - a) + a := by rw [smul_inv_smul₀ hlam]
      _ = z := sub_add_cancel z a
  have hTS (u : E) : T (S u) = u := by
    calc
      T (S u) = lam⁻¹ • (lam • u + a - a) := rfl
      _ = lam⁻¹ • (lam • u) := by simp
      _ = u := inv_smul_smul₀ hlam u
  have hquad (u : E) :
      ((1 / 2 : ℝ) * ‖S u - S x‖ ^ (2 : ℕ)) =
        lam ^ 2 * ((1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ)) := by
    change ((1 / 2 : ℝ) * ‖(lam • u + a) - (lam • x + a)‖ ^ (2 : ℕ)) =
      lam ^ 2 * ((1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ))
    rw [add_sub_add_right_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs]
    ring_nf
    simp [sq_abs]
    ring
  have hobjective (u : E) :
      proximal_objective g' (S x) (S u) = s * proximal_objective f x u := by
    calc
      proximal_objective g' (S x) (S u)
          = s * g (lam • u + a) +
              ((((lam ^ 2 : ℝ) * ((1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ)) : ℝ)) : EReal) := by
              rw [proximal_objective, hquad]
              simp [g', s, S]
      _ = s * g (lam • u + a) +
            s * ((((1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) : ℝ)) : EReal) := by
              simp [s, EReal.coe_mul]
      _ = s * (g (lam • u + a) +
            ((((1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) : ℝ)) : EReal)) := by
              rw [EReal.left_distrib_of_nonneg_of_ne_top hs_nonneg hs_top]
      _ = s * proximal_objective f x u := by
              simp [proximal_objective, f]
  have hobjective_inv (z : E) :
      proximal_objective g' (S x) z = s * proximal_objective f x (T z) := by
    calc
      proximal_objective g' (S x) z
          = proximal_objective g' (S x) (S (T z)) := by rw [hST z]
      _ = s * proximal_objective f x (T z) := hobjective (T z)
  have hmem_transport (u : E) :
      u ∈ prox[f] x ↔ S u ∈ prox[g'] (S x) := by
    rw [mem_proximal_mapping_iff, mem_proximal_mapping_iff, isMinOn_univ_iff, isMinOn_univ_iff]
    constructor
    · intro hu z
      have huz :
          s * proximal_objective f x u ≤ s * proximal_objective f x (T z) :=
        mul_le_mul_of_nonneg_left (hu (T z)) hs_nonneg
      rw [← hobjective u, ← hobjective_inv z] at huz
      exact huz
    · intro hu v
      have huv :
          s * proximal_objective f x (T (S u)) ≤
            s * proximal_objective f x v := by
        rw [← hobjective_inv (S u), ← hobjective v]
        exact hu (S v)
      have huv' :
          (s * proximal_objective f x (T (S u))) / s ≤
            (s * proximal_objective f x v) / s :=
        EReal.monotone_div_right_of_nonneg hs_nonneg huv
      rw [mul_comm s (proximal_objective f x (T (S u))),
        mul_comm s (proximal_objective f x v),
        ← EReal.mul_div_right,
        ← EReal.mul_div_right,
        EReal.div_mul_cancel hs_bot hs_top hs_zero,
        EReal.div_mul_cancel hs_bot hs_top hs_zero,
        hTS u] at huv'
      exact huv'
  ext u
  constructor
  · intro hu
    rw [Set.mem_image]
    exact ⟨S u, (hmem_transport u).mp hu, hTS u⟩
  · rintro ⟨z, hz, rfl⟩
    exact (hmem_transport (T z)).mpr (by simpa [hST z] using hz)

end

open scoped Pointwise RealInnerProductSpace

variable [InnerProductSpace ℝ E]

/-- Adding the quadratic-linear perturbation `(c / 2) ‖u‖² + ⟪a, u⟫` with `-1 < c`
transforms the proximal mapping into that of the objective scaled by `(c + 1)⁻¹` at the
shifted point `(c + 1)⁻¹ • (x - a)`. -/
public theorem proximal_mapping_quadratic_perturbation
    (g : E → EReal) (c : ℝ) (hc : -1 < c) (a x : E) :
    prox[g + fun u ↦ (((c / 2 : ℝ) * ‖u‖ ^ 2 + ⟪a, u⟫ : ℝ) : EReal)] x =
      prox[((c + 1)⁻¹ : EReal) • g] (((c + 1)⁻¹) • (x - a)) := by
  set f : E → EReal := g + fun u ↦ (((c / 2 : ℝ) * ‖u‖ ^ 2 + ⟪a, u⟫ : ℝ) : EReal)
  set s : ℝ := c + 1
  set x' : E := s⁻¹ • (x - a)
  set g' : E → EReal := (s⁻¹ : EReal) • g
  set δ : ℝ := (1 / 2 : ℝ) * ‖x‖ ^ 2 - ((c + 1) / 2 : ℝ) * ‖x'‖ ^ 2
  have hs : 0 < s := by
    dsimp [s]
    linarith
  have hs_mul_inv : (s : EReal) * (s⁻¹ : EReal) = 1 := by
    change ((s * s⁻¹ : ℝ) : EReal) = 1
    exact_mod_cast mul_inv_cancel₀ hs.ne'
  have hobjective (u : E) :
      proximal_objective f x u =
        ((s : EReal) * proximal_objective g' x' u) +
          (δ : EReal) := by
    have hreal :
        (((c / 2 : ℝ) * ‖u‖ ^ 2) + ⟪a, u⟫ : ℝ) + (1 / 2 : ℝ) * ‖u - x‖ ^ 2 =
          s * ((1 / 2 : ℝ) * ‖u - x'‖ ^ 2) + δ := by
      rw [norm_sub_sq_real, norm_sub_sq_real, inner_smul_right, inner_sub_right]
      rw [real_inner_comm a u]
      simp only [x', δ, s, one_div]
      set α : ℝ := ⟪a, u⟫
      set β : ℝ := ⟪u, x⟫
      ring_nf
      have hsum : c * (1 + c)⁻¹ + (1 + c)⁻¹ = (1 : ℝ) := by
        calc
          c * (1 + c)⁻¹ + (1 + c)⁻¹ = (c + 1) * (1 + c)⁻¹ := by ring
          _ = 1 := by
            rw [show c + 1 = 1 + c by ring, mul_inv_cancel₀]
            linarith
      have hα : α * 2 = c * α * (1 + c)⁻¹ * 2 + α * (1 + c)⁻¹ * 2 := by
        calc
          α * 2 = (c * (1 + c)⁻¹ + (1 + c)⁻¹) * (α * 2) := by rw [hsum, one_mul]
          _ = c * α * (1 + c)⁻¹ * 2 + α * (1 + c)⁻¹ * 2 := by ring
      have hβ : β * 2 = c * β * (1 + c)⁻¹ * 2 + β * (1 + c)⁻¹ * 2 := by
        calc
          β * 2 = (c * (1 + c)⁻¹ + (1 + c)⁻¹) * (β * 2) := by rw [hsum, one_mul]
          _ = c * β * (1 + c)⁻¹ * 2 + β * (1 + c)⁻¹ * 2 := by ring
      nlinarith [hα, hβ]
    have hreal_ereal :
        (((((c / 2 : ℝ) * ‖u‖ ^ 2) + ⟪a, u⟫ +
            (1 / 2 : ℝ) * ‖u - x‖ ^ 2 : ℝ)) : EReal) =
          (((s * ((1 / 2 : ℝ) * ‖u - x'‖ ^ 2) + δ : ℝ) : EReal)) := by
      exact_mod_cast hreal
    calc
      proximal_objective f x u
        = g u + (((((c / 2 : ℝ) * ‖u‖ ^ 2) + ⟪a, u⟫ +
            (1 / 2 : ℝ) * ‖u - x‖ ^ 2 : ℝ)) : EReal) := by
            simp [f, proximal_objective, EReal.coe_add, EReal.coe_mul, add_assoc, add_comm]
      _ = g u + (((s * ((1 / 2 : ℝ) * ‖u - x'‖ ^ 2) + δ : ℝ) : EReal)) := by
            rw [hreal_ereal]
      _ = g u + ((s : EReal) *
            ((((1 / 2 : ℝ) * ‖u - x'‖ ^ 2 : ℝ)) : EReal)) + (δ : EReal) := by
            rw [EReal.coe_add, EReal.coe_mul]
            ac_rfl
      _ = ((s : EReal) * proximal_objective g' x' u) + (δ : EReal) := by
            have hg :
                (s : EReal) * ((s⁻¹ : EReal) * g u) = g u := by
              simpa [mul_assoc] using congrArg (fun z : EReal ↦ z * g u) hs_mul_inv
            dsimp [proximal_objective]
            rw [EReal.left_distrib_of_nonneg_of_ne_top]
            · let q : EReal := ((((1 / 2 : ℝ) * ‖u - x'‖ ^ 2 : ℝ)) : EReal)
              simpa [g', q, add_assoc] using
                congrArg
                  (fun t : EReal ↦ t + ((s : EReal) * q) + (δ : EReal))
                  hg.symm
            · exact_mod_cast hs.le
            · exact EReal.coe_ne_top _
  simpa [f, g', s, x'] using
    prox_eq_of_proximal_objective_eq_pos_mul_add_const
      hs hobjective


/-- Every proximal point of a proper function belongs to its effective domain. -/
lemma proximal_point_mem_effective_domain
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f) (x : E)
    {u : E} (hu : u ∈ prox[f] x) : u ∈ effective_domain f := by
  rcases hf_proper.effective_domain_nonempty with ⟨u0, hu0_eff⟩
  have hu_min : ∀ v, proximal_objective f x u ≤ proximal_objective f x v := by
    rw [mem_proximal_mapping_iff, isMinOn_univ_iff] at hu
    exact hu
  have hu_obj : proximal_objective f x u ≤ proximal_objective f x u0 := hu_min u0
  have hu0_val : f u0 = (((f u0).toReal : ℝ) : EReal) :=
    (EReal.coe_toReal (mem_effective_domain.mp hu0_eff).ne (hf_proper.ne_bot u0)).symm
  have hu0_obj_top : proximal_objective f x u0 < ⊤ := by
    rw [proximal_objective_apply, hu0_val]
    exact EReal.add_lt_top (EReal.coe_ne_top _) (EReal.coe_ne_top _)
  have hu_obj_top : proximal_objective f x u < ⊤ := lt_of_le_of_lt hu_obj hu0_obj_top
  have hfu_top : f u ≠ ⊤ := by
    intro hfu
    have hobj_top : proximal_objective f x u = ⊤ := by
      rw [proximal_objective_apply, hfu, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    rw [hobj_top] at hu_obj_top
    simp at hu_obj_top
  exact mem_effective_domain.mpr (lt_top_iff_ne_top.mpr hfu_top)

/-- A singleton proximal point of a proper convex function belongs to its effective domain
and its residual gives an inner-product support inequality throughout that domain. -/
lemma proximal_singleton_support
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_convex : is_convex_function f) (x u : E) (hprox : prox[f] x = {u}) :
    u ∈ effective_domain f ∧
      ∀ y ∈ effective_domain f,
        ((inner ℝ (x - u) (y - u) : ℝ) : EReal) ≤ f y - f u := by
  have hne_bot : ∀ z ∈ effective_domain f, f z ≠ ⊥ :=
    fun z _ ↦ hf_proper.ne_bot z
  have hfconvOn : ConvexOn ℝ (effective_domain f) (fun z ↦ (f z).toReal) :=
    convexOn_toReal_of_is_convex_function hf_convex hne_bot
  have hu_mem : u ∈ prox[f] x := by simpa [hprox]
  have hu_eff : u ∈ effective_domain f :=
    proximal_point_mem_effective_domain f hf_proper x hu_mem
  refine ⟨hu_eff, ?_⟩
  intro y hy_eff
  by_cases hyu : y = u
  · subst y
    have hsupport_add : ((0 : EReal) + f u) ≤ f u := by simp
    have hzero : (0 : EReal) ≤ f u - f u :=
      (EReal.le_sub_iff_add_le (.inl (hf_proper.ne_bot u))
        (.inl (mem_effective_domain.mp hu_eff).ne)).2 hsupport_add
    simpa using hzero
  · set A : ℝ := inner ℝ (x - u) (y - u) - ((f y).toReal - (f u).toReal)
    set B : ℝ := (1 / 2 : ℝ) * ‖y - u‖ ^ (2 : ℕ)
    have hA_le_tB : ∀ {t : ℝ}, 0 < t → t ≤ 1 → A ≤ t * B := by
      intro t ht_pos ht_one
      have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_pos.le, ht_one⟩
      let z : E := t • y + (1 - t) • u
      have hz_eff : z ∈ effective_domain f :=
        combo_mem_effective_domain_of_is_convex_function hf_convex hy_eff hu_eff ht_mem
      have hy_val : f y = (((f y).toReal : ℝ) : EReal) :=
        (EReal.coe_toReal (mem_effective_domain.mp hy_eff).ne (hf_proper.ne_bot y)).symm
      have hu_min : proximal_objective f x u ≤ proximal_objective f x z := by
        rw [mem_proximal_mapping_iff, isMinOn_univ_iff] at hu_mem
        exact hu_mem z
      have hu_val : f u = (((f u).toReal : ℝ) : EReal) :=
        (EReal.coe_toReal (mem_effective_domain.mp hu_eff).ne (hf_proper.ne_bot u)).symm
      have hz_val : f z = (((f z).toReal : ℝ) : EReal) :=
        (EReal.coe_toReal (mem_effective_domain.mp hz_eff).ne (hf_proper.ne_bot z)).symm
      have hu_obj_real :
          (f u).toReal + (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) ≤
            (f z).toReal + (1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ) := by
        have hu_min' := hu_min
        rw [proximal_objective_apply, proximal_objective_apply, hu_val, hz_val] at hu_min'
        have hu_min'' :
            ((((f u).toReal + (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) : ℝ)) : EReal) ≤
              ((((f z).toReal + (1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ) : ℝ)) : EReal) := by
          simpa [EReal.coe_add] using hu_min'
        exact EReal.coe_le_coe_iff.mp hu_min''
      have hsum : t + (1 - t) = 1 := by linarith
      have hz_conv :
          (f z).toReal ≤ t * (f y).toReal + (1 - t) * (f u).toReal :=
        hfconvOn.2 hy_eff hu_eff ht_pos.le (sub_nonneg.mpr ht_one) hsum
      have hz_sub : z - u = t • (y - u) := by
        have hz_def : z = u + t • (y - u) := by
          dsimp [z]
          rw [smul_sub]
          module
        calc
          z - u = (u + t • (y - u)) - u := by rw [hz_def]
          _ = t • (y - u) := by abel
      have hinner_smul :
          inner ℝ (u - x) (t • (y - u)) = -t * inner ℝ (x - u) (y - u) := by
        have hinner_base : inner ℝ (u - x) (y - u) = -inner ℝ (x - u) (y - u) := by
          have hneg : u - x = -(x - u) := by abel
          rw [hneg, inner_neg_left]
        rw [inner_smul_right]
        rw [hinner_base]
        ring
      have hnorm_smul :
          (1 / 2 : ℝ) * ‖t • (y - u)‖ ^ (2 : ℕ) = t ^ (2 : ℕ) * B := by
        dsimp [B]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_pos.le]
        ring
      have hz_quad :
          (1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ) =
            (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) - t * inner ℝ (x - u) (y - u) +
              t ^ (2 : ℕ) * B := by
        calc
          (1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ) =
              (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) + inner ℝ (u - x) (z - u) +
                (1 / 2 : ℝ) * ‖z - u‖ ^ (2 : ℕ) := InnerProductSpace.half_norm_sub_sq_translate x u z
          _ = (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) - t * inner ℝ (x - u) (y - u) +
                t ^ (2 : ℕ) * B := by
            rw [hz_sub, hinner_smul, hnorm_smul]
            ring
      have hstep :
          (f u).toReal + inner ℝ (x - u) (y - u) - (f y).toReal ≤ t * B := by
        nlinarith [hu_obj_real, hz_conv, hz_quad]
      simpa [A, B, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hstep
    have hB_nonneg : 0 ≤ B := by dsimp [B]; positivity
    have hA_nonpos : A ≤ 0 := by
      by_contra hA
      have hA_pos : 0 < A := lt_of_not_ge hA
      let t : ℝ := min 1 (A / (B + 1))
      have ht_pos : 0 < t := by
        dsimp [t]
        refine lt_min (by norm_num) ?_
        exact div_pos hA_pos (by linarith)
      have ht_one : t ≤ 1 := by dsimp [t]; exact min_le_left _ _
      have hAt : A ≤ t * B := hA_le_tB ht_pos ht_one
      have ht_bound : t ≤ A / (B + 1) := by dsimp [t]; exact min_le_right _ _
      have hmul_bound : t * B ≤ A * B / (B + 1) := by
        have := mul_le_mul_of_nonneg_right ht_bound hB_nonneg
        simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
      have hstrict : A * B / (B + 1) < A := by
        have hden_pos : 0 < B + 1 := by linarith
        field_simp [hden_pos.ne']
        nlinarith [hA_pos, hB_nonneg]
      exact (not_lt_of_ge (le_trans hAt hmul_bound)) hstrict
    have hreal : inner ℝ (x - u) (y - u) ≤ (f y).toReal - (f u).toReal := by
      dsimp [A] at hA_nonpos
      linarith
    have hsupport_add_real :
        inner ℝ (x - u) (y - u) + (f u).toReal ≤ (f y).toReal := by linarith
    have hsupport_addE :
        (((inner ℝ (x - u) (y - u) + (f u).toReal : ℝ) : EReal)) ≤
          (((f y).toReal : ℝ) : EReal) := EReal.coe_le_coe hsupport_add_real
    have hu_val : f u = (((f u).toReal : ℝ) : EReal) :=
      (EReal.coe_toReal (mem_effective_domain.mp hu_eff).ne (hf_proper.ne_bot u)).symm
    have hy_val : f y = (((f y).toReal : ℝ) : EReal) :=
      (EReal.coe_toReal (mem_effective_domain.mp hy_eff).ne (hf_proper.ne_bot y)).symm
    have hsupport_add :
        ((inner ℝ (x - u) (y - u) : ℝ) : EReal) + f u ≤ f y := by
      rw [hu_val, hy_val]
      simpa [EReal.coe_add] using hsupport_addE
    exact (EReal.le_sub_iff_add_le (.inl (hf_proper.ne_bot u))
      (.inl (mem_effective_domain.mp hu_eff).ne)).2 hsupport_add

open InnerProductSpace (toDualMap)

/-- Singleton proximal points of a proper lower semicontinuous convex function satisfy
the firm nonexpansive inner-product inequality. -/
theorem prox_eq_singleton_firmly_nonexpansive
    (f : E → EReal)
    (x y u v : E)
    (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f)
    (hf_convex : is_convex_function f)
    (hx : prox[f] x = {u}) (hy : prox[f] y = {v}) :
    inner ℝ (x - y) (u - v) ≥ ‖u - v‖ ^ (2 : ℕ) := by
  -- The source theorem needs the original proper/closed/convex hypotheses; singleton proximal
  -- data alone is not enough outside the convex setting.
  let _ := hf_closed
  -- Convert the singleton proximal identities into the canonical strong-dual subgradients.
  have hx_sub :
      toDualMap ℝ E (x - u) ∈ strongDualSubdifferential f u := by
    rcases proximal_singleton_support f hf_proper hf_convex x u hx with
      ⟨hu_eff, hsupport⟩
    rw [mem_strongDualSubdifferential, mem_subdifferential,
      is_subgradient_at_iff_forall_mem_effective_domain]
    refine ⟨hu_eff, ?_⟩
    intro z hz
    have hsupport_add :
        ((inner ℝ (x - u) (z - u) : ℝ) : EReal) + f u ≤ f z :=
      (EReal.le_sub_iff_add_le (.inl (hf_proper.ne_bot u))
        (.inl (mem_effective_domain.mp hu_eff).ne)).1 (hsupport z hz)
    change f z ≥ f u + (((inner ℝ (x - u) (z - u) : ℝ) : EReal))
    simpa [ge_iff_le, add_comm, add_left_comm, add_assoc] using hsupport_add
  have hy_sub :
      toDualMap ℝ E (y - v) ∈ strongDualSubdifferential f v := by
    rcases proximal_singleton_support f hf_proper hf_convex y v hy with
      ⟨hv_eff, hsupport⟩
    rw [mem_strongDualSubdifferential, mem_subdifferential,
      is_subgradient_at_iff_forall_mem_effective_domain]
    refine ⟨hv_eff, ?_⟩
    intro z hz
    have hsupport_add :
        ((inner ℝ (y - v) (z - v) : ℝ) : EReal) + f v ≤ f z :=
      (EReal.le_sub_iff_add_le (.inl (hf_proper.ne_bot v))
        (.inl (mem_effective_domain.mp hv_eff).ne)).1 (hsupport z hz)
    change f z ≥ f v + (((inner ℝ (y - v) (z - v) : ℝ) : EReal))
    simpa [ge_iff_le, add_comm, add_left_comm, add_assoc] using hsupport_add
  -- Feed the two residual subgradients into the owner-level firm nonexpansive inequality.
  exact
    toDualMap_sub_mem_strongDualSubdifferential_firmly_nonexpansive
      (f := f) x y u v hx_sub hy_sub (hf_proper.ne_bot u) (hf_proper.ne_bot v)

/-- The distance between singleton proximal points of a proper lower semicontinuous convex
function is at most the distance between their base points. -/
theorem prox_eq_singleton_nonexpansive
    (f : E → EReal)
    (x y u v : E)
    (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f)
    (hf_convex : is_convex_function f)
    (hx : prox[f] x = {u}) (hy : prox[f] y = {v}) :
    ‖u - v‖ ≤ ‖x - y‖ := by
  -- Apply `prox_eq_singleton_firmly_nonexpansive` under the same textbook hypotheses and then use
  -- `real_inner_le_norm`.
  have hfirm :=
    prox_eq_singleton_firmly_nonexpansive
      (f := f) x y u v hf_proper hf_closed hf_convex hx hy
  -- Bound the firm inner product by Cauchy--Schwarz to reach a scalar inequality.
  have hcs : inner ℝ (x - y) (u - v) ≤ ‖x - y‖ * ‖u - v‖ := by
    exact real_inner_le_norm (x - y) (u - v)
  have hbound : ‖u - v‖ ^ (2 : ℕ) ≤ ‖x - y‖ * ‖u - v‖ := by
    linarith
  -- Normalize the square and conclude using nonnegativity of norms.
  rw [pow_two] at hbound
  nlinarith [hbound, norm_nonneg (u - v), norm_nonneg (x - y)]


section

open Set Filter EuclideanGeometry

variable [ProperSpace E]

/-- The proximal objective of a proper convex extended-real-valued function on a proper real
inner product space is coercive at every base point. -/
public theorem proximal_objective_coercive_of_proper_convex
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_convex : is_convex_function f) (x : E) :
    IsCoerciveExtendedRealFunction (proximal_objective f x) := by
  -- Local instance justification (proof-local temporary data): ProperSpace E implies local compactness, which supplies FiniteDimensional ℝ E for the canonical intrinsic-interior and algebraic-subgradient APIs and the conversion to a continuous linear functional; no finite-dimensional hypothesis is added to the theorem.
  letI : FiniteDimensional ℝ E := FiniteDimensional.of_locallyCompactSpace ℝ
  rcases (intrinsicInterior_nonempty (effective_domain_convex_of_is_convex_function hf_convex)).2
      hf_proper.effective_domain_nonempty with ⟨u0, hu0ri⟩
  have hu0_eff : u0 ∈ effective_domain f := intrinsicInterior_subset hu0ri
  rcases subdifferential_nonempty_at_relativeInterior_point f u0 hf_convex hu0ri with ⟨g0, hg0⟩
  let g0c : StrongDual ℝ E := LinearMap.toContinuousLinearMap g0
  refine
    { ne_bot := ?_, effective_domain_nonempty := ?_, tendsto_top := ?_ }
  · intro u
    -- The quadratic penalty is finite, so the proximal objective inherits `f`'s exclusion of `⊥`.
    rw [proximal_objective_apply, EReal.add_ne_bot_iff]
    exact ⟨hf_proper.ne_bot u, EReal.coe_ne_bot _⟩
  · refine hf_proper.effective_domain_nonempty.mono ?_
    intro u hu
    -- Any finite point of `f` stays finite after adding the quadratic penalty.
    rw [mem_effective_domain] at hu ⊢
    simpa [proximal_objective_apply] using
      EReal.add_lt_top hu.ne (EReal.coe_ne_top _)
  · rw [EReal.tendsto_nhds_top_iff_real]
    intro b
    have hg0' := (mem_subdifferential.mp hg0).2
    let c : ℝ := (f u0).toReal - ‖g0c‖ * ‖u0‖ - (‖x‖ + ‖g0c‖) ^ (2 : ℕ)
    have hlower : ∀ u : E,
        (((1 / 4 : ℝ) * ‖u‖ ^ (2 : ℕ) + c : ℝ) : EReal) ≤ proximal_objective f x u := by
      intro u
      -- The subgradient inequality gives an affine lower support for `f`.
      have hsubgrad : f u0 + (g0 u - g0 u0 : EReal) ≤ f u := by
        simpa [LinearMap.map_sub] using hg0' u
      have hlinear : -(‖g0c‖ * (‖u‖ + ‖u0‖)) ≤ g0 u - g0 u0 := by
        have hop : ‖g0c (u - u0)‖ ≤ ‖g0c‖ * ‖u - u0‖ := g0c.le_opNorm (u - u0)
        have htri : ‖u - u0‖ ≤ ‖u‖ + ‖u0‖ := by
          simpa [sub_eq_add_neg, add_comm] using norm_sub_le u u0
        have hleft : -(‖g0c‖ * ‖u - u0‖) ≤ g0c (u - u0) :=
          neg_le_of_abs_le hop
        have hmul : ‖g0c‖ * ‖u - u0‖ ≤ ‖g0c‖ * (‖u‖ + ‖u0‖) :=
          mul_le_mul_of_nonneg_left htri (norm_nonneg _)
        calc
          -(‖g0c‖ * (‖u‖ + ‖u0‖)) ≤ -(‖g0c‖ * ‖u - u0‖) := by nlinarith
          _ ≤ g0c (u - u0) := hleft
          _ = g0 u - g0 u0 := by simp [g0c, LinearMap.map_sub]
      -- The quadratic penalty controls the translation by `x`.
      have hquad : (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) ≥
          (1 / 2 : ℝ) * ‖u‖ ^ (2 : ℕ) - ‖x‖ * ‖u‖ := by
        have hnorm := norm_sub_sq_real u x
        nlinarith [real_inner_le_norm u x]
      -- Absorb the remaining linear term into a quarter of the quadratic growth.
      have habsorb : (1 / 4 : ℝ) * ‖u‖ ^ (2 : ℕ) - (‖x‖ + ‖g0c‖) ^ (2 : ℕ) ≤
          (1 / 2 : ℝ) * ‖u‖ ^ (2 : ℕ) - (‖x‖ + ‖g0c‖) * ‖u‖ := by
        nlinarith [sq_nonneg (‖u‖ / 2 - (‖x‖ + ‖g0c‖))]
      have habsorb' :
          (1 / 4 : ℝ) * ‖u‖ ^ (2 : ℕ) + c ≤
            (f u0).toReal - ‖g0c‖ * ‖u0‖ +
              ((1 / 2 : ℝ) * ‖u‖ ^ (2 : ℕ) - (‖x‖ + ‖g0c‖) * ‖u‖) := by
        dsimp [c]
        nlinarith [habsorb]
      have hrough :
          (f u0).toReal - ‖g0c‖ * ‖u0‖ +
              ((1 / 2 : ℝ) * ‖u‖ ^ (2 : ℕ) - (‖x‖ + ‖g0c‖) * ‖u‖) ≤
            (f u0).toReal + (g0 u - g0 u0) + (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) := by
        nlinarith [hlinear, hquad]
      calc
        (((1 / 4 : ℝ) * ‖u‖ ^ (2 : ℕ) + c : ℝ) : EReal)
            ≤ ((((f u0).toReal - ‖g0c‖ * ‖u0‖) +
                ((1 / 2 : ℝ) * ‖u‖ ^ (2 : ℕ) - (‖x‖ + ‖g0c‖) * ‖u‖) : ℝ) : EReal) := by
              exact_mod_cast habsorb'
        _ ≤ ((((f u0).toReal : ℝ) + (g0 u - g0 u0) +
            (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) : ℝ) : EReal) := by
              exact_mod_cast hrough
        _ = f u0 + ((g0 u - g0 u0 : ℝ) : EReal) +
            ((((1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) : ℝ)) : EReal) := by
              simp [EReal.coe_toReal (mem_effective_domain.mp hu0_eff).ne (hf_proper.ne_bot u0),
                add_assoc]
        _ ≤ f u + ((((1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) : ℝ)) : EReal) := by
              simpa [add_assoc, add_left_comm, add_comm] using
                add_le_add_right hsubgrad
                  ((((1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) : ℝ)) : EReal)
        _ = proximal_objective f x u := by
              simp [proximal_objective_apply]
    have hquad_tendsto :
        Tendsto (fun u : E ↦ (1 / 4 : ℝ) * ‖u‖ ^ (2 : ℕ) + c) (comap norm atTop) atTop := by
      have hpow : Tendsto (fun r : ℝ ↦ (1 / 4 : ℝ) * r ^ (2 : ℕ)) atTop atTop := by
        exact Filter.tendsto_const_mul_pow_atTop (n := 2) (by norm_num) (by norm_num)
      have hpowc : Tendsto (fun r : ℝ ↦ (1 / 4 : ℝ) * r ^ (2 : ℕ) + c) atTop atTop := by
        simpa using tendsto_atTop_add_const_right atTop c hpow
      exact hpowc.comp
        (Filter.tendsto_comap : Tendsto norm (comap norm atTop) atTop)
    filter_upwards [hquad_tendsto.eventually_gt_atTop b] with u hu
    exact lt_of_lt_of_le
      (show (b : EReal) < (((1 / 4 : ℝ) * ‖u‖ ^ (2 : ℕ) + c : ℝ) : EReal) by
        exact_mod_cast hu)
      (hlower u)

/-- Two proximal points of a proper convex extended-real-valued function at the same base point
in a real inner product space coincide. -/
public theorem eq_of_mem_proximal_mapping_of_mem_proximal_mapping
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_convex : is_convex_function f) (x y z : E)
    (hy : y ∈ prox[f] x) (hz : z ∈ prox[f] x) : y = z := by
  rw [mem_proximal_mapping_iff, isMinOn_univ_iff] at hy hz
  rcases hf_proper.effective_domain_nonempty with ⟨u0, hu0_eff⟩
  have hy_eff : y ∈ effective_domain f := by
    -- Compare the minimizing value at `y` with one finite comparison point in the domain of `f`.
    have hy_obj : proximal_objective f x y ≤ proximal_objective f x u0 := hy u0
    have hu0_obj_top : proximal_objective f x u0 < ⊤ := by
      simpa [proximal_objective_apply] using
        EReal.add_lt_top (mem_effective_domain.mp hu0_eff).ne (EReal.coe_ne_top _)
    have hy_top' : proximal_objective f x y < ⊤ := lt_of_le_of_lt hy_obj hu0_obj_top
    have hy_top : f y ≠ ⊤ := by
      intro hfy
      have hobj_top : proximal_objective f x y = ⊤ := by
        rw [proximal_objective_apply, hfy, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      rw [hobj_top] at hy_top'
      simp at hy_top'
    exact mem_effective_domain.mpr (lt_top_iff_ne_top.mpr hy_top)
  have hz_eff : z ∈ effective_domain f := by
    -- The same finiteness argument applies to `z`.
    have hz_obj : proximal_objective f x z ≤ proximal_objective f x u0 := hz u0
    have hu0_obj_top : proximal_objective f x u0 < ⊤ := by
      simpa [proximal_objective_apply] using
        EReal.add_lt_top (mem_effective_domain.mp hu0_eff).ne (EReal.coe_ne_top _)
    have hz_top' : proximal_objective f x z < ⊤ := lt_of_le_of_lt hz_obj hu0_obj_top
    have hz_top : f z ≠ ⊤ := by
      intro hfz
      have hobj_top : proximal_objective f x z = ⊤ := by
        rw [proximal_objective_apply, hfz, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      rw [hobj_top] at hz_top'
      simp at hz_top'
    exact mem_effective_domain.mpr (lt_top_iff_ne_top.mpr hz_top)
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    norm_num
  have hm_eq : midpoint ℝ y z = (1 / 2 : ℝ) • y + (1 - (1 / 2 : ℝ)) • z := by
    calc
      midpoint ℝ y z = (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z := by
        simpa [smul_add] using midpoint_eq_smul_add ℝ y z
      _ = (1 / 2 : ℝ) • y + (1 - (1 / 2 : ℝ)) • z := by
        congr 1
        ring
  have hm_eff : midpoint ℝ y z ∈ effective_domain f := by
    -- Convexity keeps the midpoint inside the effective domain.
    simpa [hm_eq] using
      combo_mem_effective_domain_of_is_convex_function hf_convex hy_eff hz_eff hhalf
  let py : ℝ := (f y).toReal + (1 / 2 : ℝ) * ‖y - x‖ ^ (2 : ℕ)
  let pz : ℝ := (f z).toReal + (1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ)
  let pm : ℝ := (f (midpoint ℝ y z)).toReal + (1 / 2 : ℝ) * ‖midpoint ℝ y z - x‖ ^ (2 : ℕ)
  have hpy : proximal_objective f x y = (py : EReal) := by
    simp [py, proximal_objective_apply,
      EReal.coe_toReal (mem_effective_domain.mp hy_eff).ne (hf_proper.ne_bot y)]
  have hpz : proximal_objective f x z = (pz : EReal) := by
    simp [pz, proximal_objective_apply,
      EReal.coe_toReal (mem_effective_domain.mp hz_eff).ne (hf_proper.ne_bot z)]
  have hpm : proximal_objective f x (midpoint ℝ y z) = (pm : EReal) := by
    simp [pm, proximal_objective_apply,
      EReal.coe_toReal (mem_effective_domain.mp hm_eff).ne (hf_proper.ne_bot _)]
  have hy_le_pm : py ≤ pm := by
    -- Both `y` and `z` minimize the same proximal objective, so each is no larger than the
    -- midpoint value.
    have htmp := hy (midpoint ℝ y z)
    rw [hpy, hpm] at htmp
    exact EReal.coe_le_coe_iff.mp htmp
  have hz_le_pm : pz ≤ pm := by
    have htmp := hz (midpoint ℝ y z)
    rw [hpz, hpm] at htmp
    exact EReal.coe_le_coe_iff.mp htmp
  have hpy_le_pz : py ≤ pz := by
    have htmp := hy z
    rw [hpy, hpz] at htmp
    exact EReal.coe_le_coe_iff.mp htmp
  have hpz_le_py : pz ≤ py := by
    have htmp := hz y
    rw [hpz, hpy] at htmp
    exact EReal.coe_le_coe_iff.mp htmp
  have hpy_eq_pz : py = pz := le_antisymm hpy_le_pz hpz_le_py
  have hmid_real : (f (midpoint ℝ y z)).toReal ≤ ((f y).toReal + (f z).toReal) / 2 := by
    have hconv_real := convexOn_toReal_of_is_convex_function hf_convex
      (fun u _ ↦ hf_proper.ne_bot u)
    have hconv_mid :
        (f ((1 / 2 : ℝ) • y + (1 - (1 / 2 : ℝ)) • z)).toReal ≤
          (1 / 2 : ℝ) • (f y).toReal + (1 - (1 / 2 : ℝ)) • (f z).toReal :=
      hconv_real.2 hy_eff hz_eff (by norm_num) (by norm_num) (by norm_num)
    rw [← hm_eq] at hconv_mid
    norm_num [smul_eq_mul] at hconv_mid
    linarith
  have hmid_quad : (1 / 2 : ℝ) * ‖midpoint ℝ y z - x‖ ^ (2 : ℕ) =
      (1 / 4 : ℝ) * (‖y - x‖ ^ (2 : ℕ) + ‖z - x‖ ^ (2 : ℕ)) -
        (1 / 8 : ℝ) * ‖y - z‖ ^ (2 : ℕ) := by
    -- The Euclidean midpoint identity isolates the strict loss term `‖y - z‖² / 8`.
    have hdist := EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq
      x y z
    have hdist' : ‖y - x‖ ^ (2 : ℕ) + ‖z - x‖ ^ (2 : ℕ) =
        2 * (‖midpoint ℝ y z - x‖ ^ (2 : ℕ) + (‖y - z‖ / 2) ^ (2 : ℕ)) := by
      simpa [dist_eq_norm, norm_sub_rev, add_comm, add_left_comm, add_assoc] using hdist
    nlinarith [hdist']
  have hpm_upper : pm ≤ (py + pz) / 2 - (1 / 8 : ℝ) * ‖y - z‖ ^ (2 : ℕ) := by
    -- Combining convexity of `f` with the quadratic midpoint identity yields a strict upper bound
    -- unless `y = z`.
    dsimp [pm, py, pz]
    nlinarith [hmid_real, hmid_quad]
  have hnorm_sq : ‖y - z‖ ^ (2 : ℕ) = 0 := by
    nlinarith [hy_le_pm, hz_le_pm, hpm_upper, hpy_eq_pz]
  exact sub_eq_zero.mp (norm_eq_zero.mp (eq_zero_of_pow_eq_zero hnorm_sq))

/-- The proximal set of a proper lower semicontinuous convex extended-real-valued function on a
proper real inner product space is a singleton at every base point. -/
public theorem prox_eq_singleton_of_proper_closed_convex
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f) (x : E) :
    ∃ y : E, prox[f] x = {y} := by
  have hcoercive := proximal_objective_coercive_of_proper_convex f hf_proper hf_convex x
  rcases attains_min_on_closed_set_of_coercive (proximal_objective f x)
      (lowerSemicontinuous_proximal_objective hf_closed x) hcoercive isClosed_univ
      (by simpa using hcoercive.effective_domain_nonempty) with ⟨y, -, hy_min⟩
  refine ⟨y, Set.eq_singleton_iff_unique_mem.2 ?_⟩
  constructor
  · -- The chosen minimizer is, by definition, a proximal point.
    simpa [mem_proximal_mapping_iff] using hy_min
  · intro z hz
    -- Any other proximal point coincides with `y` by uniqueness.
    exact eq_of_mem_proximal_mapping_of_mem_proximal_mapping f hf_proper hf_convex x z y hz
      (by simpa [mem_proximal_mapping_iff] using hy_min)

end

end
