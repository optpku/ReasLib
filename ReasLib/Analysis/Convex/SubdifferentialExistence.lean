module

public import ReasLib.Analysis.Convex.Subdifferential
public import ReasLib.Analysis.Convex.StrongDualSubdifferential
public import ReasLib.Analysis.Convex.EffectiveDomainInterior
public import ReasLib.Analysis.Convex.Separation
public import ReasLib.Analysis.Convex.Subgradient
public import Mathlib.LinearAlgebra.Dual.Lemmas
import ReasLib.Topology.Order.Epigraph
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

@[expose] public section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- If an extended-real-valued function takes the bottom value at an effective-domain point,
the zero algebraic linear functional belongs to its subdifferential there. -/
lemma zero_mem_subdifferential_of_eq_bot
    (f : E → EReal) (x : E) (hx : x ∈ effective_domain f) (hfx : f x = ⊥) :
    (0 : Module.Dual ℝ E) ∈ ∂ f(x) := by
  -- Rewrite the owner predicate so only the effective-domain inequality remains.
  rw [mem_subdifferential, is_subgradient_at_iff_forall_mem_effective_domain]
  refine ⟨hx, ?_⟩
  intro y hy
  -- Once `f x = ⊥`, the affine lower bound is the bottom element and is automatic.
  simp [hfx]

/-- The algebraic subdifferential of a convex extended-real-valued function on a
finite-dimensional real normed space is nonempty at every intrinsic-interior effective-domain point. -/
theorem subdifferential_nonempty_at_relativeInterior_point
    (f : E → EReal) (x : E) (hconv : is_convex_function f)
    (hx : x ∈ intrinsicInterior ℝ (effective_domain f)) :
    (∂ f(x)).Nonempty := by
  have hx_dom : x ∈ effective_domain f := intrinsicInterior_subset hx
  by_cases hfx : f x = ⊥
  · -- The `⊥` branch is immediate because every affine lower bound starts from bottom.
    exact ⟨0, zero_mem_subdifferential_of_eq_bot f x hx_dom hfx⟩
  · -- Route correction: the finite branch has to work in the direction space of
    -- `affineSpan ℝ (effective_domain f)` so that the translated effective domain has honest
    -- interior at `0`; the support functional is then normalized along the vertical direction and
    -- transported back with `dualLift`.
    let P : Submodule ℝ E := (affineSpan ℝ (effective_domain f)).direction
    let domP : Set P := {v : P | x + (v : E) ∈ effective_domain f}
    let φ : P → ℝ := fun v ↦ (f (x + (v : E))).toReal
    have hzero_int : (0 : P) ∈ interior domP := by
      simpa [P, domP] using translatedEffectiveDomainZero_mem_interior f x hx
    have hzero_dom : (0 : P) ∈ domP := interior_subset hzero_int
    have hne_bot_dom :
        ∀ y ∈ effective_domain f, f y ≠ ⊥ :=
      neBot_on_effectiveDomain_of_neBot_at_relativeInterior f x hconv hx hfx
    have hφ_convex : ConvexOn ℝ domP φ := by
      let translate : P →ᵃ[ℝ] E :=
        (AffineEquiv.vaddConst ℝ x).toAffineMap.comp P.subtype.toAffineMap
      -- The finite-valued convex restriction transports along the translation `v ↦ x + v`.
      simpa [P, domP, φ, translate, Function.comp, add_comm] using!
        (convexOn_toReal_of_is_convex_function hconv hne_bot_dom).comp_affineMap translate
    obtain ⟨L, hLne, hLsup⟩ := supportAtGraphPoint_of_convexEpigraph hφ_convex hzero_dom
    have ha : L (0, (1 : ℝ)) < 0 :=
      verticalCoefficient_strictlyNegative_of_supportOnConvexEpigraph hzero_int hLne hLsup
    let a : ℝ := L (0, (1 : ℝ))
    let horiz : Module.Dual ℝ P := L.toLinearMap.comp (LinearMap.inl ℝ P ℝ)
    let gP : Module.Dual ℝ P := ((-a)⁻¹) • horiz
    let g : Module.Dual ℝ E := Subspace.dualLift P gP
    refine ⟨g, ?_⟩
    rw [mem_subdifferential, is_subgradient_at_iff_forall_mem_effective_domain]
    refine ⟨hx_dom, ?_⟩
    intro y hy
    have hx_aff : x ∈ affineSpan ℝ (effective_domain f) := by
      exact (mem_intrinsicInterior_iff_closedBall_inter_affineSpan_subset.1 hx).1
    have hy_aff : y ∈ affineSpan ℝ (effective_domain f) := by
      exact subset_affineSpan ℝ (effective_domain f) hy
    let v : P := ⟨y - x, by
      simpa [P] using (affineSpan ℝ (effective_domain f)).vsub_mem_direction hy_aff hx_aff⟩
    have hv_dom : v ∈ domP := by
      simpa [domP, v]
    have hsupp : L (v, φ v) ≤ L (0, φ 0) := hLsup (v, φ v) hv_dom le_rfl
    have ha_ne : a ≠ 0 := ne_of_lt ha
    have hdecomp : ∀ v' : P, ∀ s : ℝ, L (v', s) = L (v', 0) + s * a := by
      intro v' s
      calc
        L (v', s) = L ((v', 0) + (0, s)) := by simp
        _ = L (v', 0) + L (0, s) := by rw [map_add]
        _ = L (v', 0) + s * a := by
          rw [show ((0 : P), s) = s • ((0 : P), (1 : ℝ)) by simp, map_smul]
          simp [a]
    have hsupp' : L (v, 0) ≤ (-a) * (φ v - φ 0) := by
      have : L (v, 0) + a * φ v ≤ a * φ 0 := by
        have htmp := hsupp
        rw [hdecomp v (φ v), hdecomp 0 (φ 0)] at htmp
        have hzero_eval : L ((0 : P), (0 : ℝ)) = 0 := by
          change L (0 : P × ℝ) = 0
          exact map_zero L
        rw [hzero_eval] at htmp
        simpa [mul_comm, add_comm, add_left_comm, add_assoc, a] using htmp
      linarith
    have hgP_apply : gP v = L (v, 0) / (-a) := by
      change (-a)⁻¹ * L (v, 0) = L (v, 0) / (-a)
      rw [div_eq_mul_inv, mul_comm]
    have hgP_bound : gP v ≤ φ v - φ 0 := by
      rw [hgP_apply]
      exact (div_le_iff₀ (neg_pos.mpr ha)).2 (by simpa [mul_comm] using hsupp')
    have hreal_bound : φ 0 + gP v ≤ φ v := by
      linarith
    have hg_apply : g (y - x) = gP v := by
      simpa [g, v] using (Subspace.dualLift_of_mem (W := P) (φ := gP) v.property)
    have hxy_real : (f x).toReal + g (y - x) ≤ (f y).toReal := by
      calc
        (f x).toReal + g (y - x) = φ 0 + gP v := by
          simp [φ, g, hg_apply]
        _ ≤ φ v := hreal_bound
        _ = (f y).toReal := by
          simp [φ, v]
    have hfy_ne_bot : f y ≠ ⊥ := hne_bot_dom y hy
    have hfx_ne_top : f x ≠ ⊤ := ne_of_lt hx_dom
    have hfy_ne_top : f y ≠ ⊤ := ne_of_lt hy
    have hfx_eq : f x = (((f x).toReal : ℝ) : EReal) :=
      (EReal.coe_toReal hfx_ne_top hfx).symm
    have hfy_eq : f y = (((f y).toReal : ℝ) : EReal) :=
      (EReal.coe_toReal hfy_ne_top hfy_ne_bot).symm
    have hxy_ereal' :
        (((f x).toReal : ℝ) : EReal) + (g (y - x) : EReal) ≤ (((f y).toReal : ℝ) : EReal) := by
      exact_mod_cast hxy_real
    have hxy_ereal : f x + (g (y - x) : EReal) ≤ f y := by
      calc
        f x + (g (y - x) : EReal) =
            (((f x).toReal : ℝ) : EReal) + (g (y - x) : EReal) := by
          rw [hfx_eq, EReal.toReal_coe]
        _ ≤ (((f y).toReal : ℝ) : EReal) := hxy_ereal'
        _ = f y := hfy_eq.symm
    exact hxy_ereal

/-- The algebraic subdifferential of a convex extended-real-valued function on a
finite-dimensional real normed space is nonempty at every interior point of its effective domain. -/
theorem subdifferential_nonempty_at_interior_point
    (f : E → EReal) (x : E) (hconvex : is_convex_function f)
    (hx : x ∈ interior (effective_domain f)) :
    (∂ f(x)).Nonempty := by
  exact subdifferential_nonempty_at_relativeInterior_point f x hconvex
    (interior_subset_intrinsicInterior hx)

/-- Every intrinsic-interior point of the effective domain of a convex extended-real-valued
function on a finite-dimensional real normed space belongs to its subdifferential domain. -/
theorem mem_subdifferential_domain_of_mem_intrinsicInterior_effective_domain
    (f : E → EReal) (x : E) (hconv : is_convex_function f)
    (hx : x ∈ intrinsicInterior ℝ (effective_domain f)) :
    x ∈ subdifferential_domain f := by
  simpa [mem_subdifferential_domain] using
    subdifferential_nonempty_at_relativeInterior_point f x hconv hx

/-- A convex extended-real-valued function on a finite-dimensional real normed space with
nonempty effective domain has nonempty algebraic subdifferential domain. -/
theorem subdifferential_domain_nonempty_of_convex_of_effective_domain_nonempty
    (f : E → EReal) (hconv : is_convex_function f) (hdom : (effective_domain f).Nonempty) :
    (subdifferential_domain f).Nonempty := by
  exact
    ((intrinsicInterior_nonempty (effective_domain_convex_of_is_convex_function hconv)).2
      hdom).mono
      (fun x hx ↦ mem_subdifferential_domain_of_mem_intrinsicInterior_effective_domain f x hconv hx)

/-- A proper convex extended-real-valued function on a finite-dimensional real normed space
has nonempty algebraic subdifferential domain. -/
theorem subdifferential_domain_nonempty_of_proper_convex
    (f : E → EReal) (hf : IsProperExtendedRealFunction f) (hconv : is_convex_function f) :
    (subdifferential_domain f).Nonempty :=
  subdifferential_domain_nonempty_of_convex_of_effective_domain_nonempty f hconv
    hf.effective_domain_nonempty

/-- A convex extended-real-valued function on a finite-dimensional real normed space with
nonempty effective domain has an effective-domain point with nonempty algebraic subdifferential. -/
theorem exists_subdifferentiable_point_in_effective_domain_of_convex
    (f : E → EReal) (hconv : is_convex_function f) (hdom : (effective_domain f).Nonempty) :
    ∃ x ∈ effective_domain f, (subdifferential f x).Nonempty := by
  rcases subdifferential_domain_nonempty_of_convex_of_effective_domain_nonempty f hconv hdom with
      ⟨x, hx⟩
  refine ⟨x, subdifferential_domain_subset_effective_domain hx, ?_⟩
  exact (mem_subdifferential_domain).1 hx

/-- A proper convex extended-real-valued function on a finite-dimensional real normed space
has an effective-domain point with nonempty algebraic subdifferential. -/
theorem exists_subdifferentiable_point_in_effective_domain_of_proper_convex
    (f : E → EReal) (hf : IsProperExtendedRealFunction f) (hconv : is_convex_function f) :
    ∃ x ∈ effective_domain f, (subdifferential f x).Nonempty :=
  exists_subdifferentiable_point_in_effective_domain_of_convex f
    hconv hf.effective_domain_nonempty

/-- The continuous-dual subdifferential of a real-valued convex function on a
finite-dimensional real normed space is nonempty at every point. -/
theorem subdifferentialAt_nonempty_of_convexOn {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (x : E) :
    (subdifferentialAt f x).Nonempty := by
  have hconvex : is_convex_function (fun y ↦ (f y : EReal)) := by
    refine (is_convex_function_iff_convexOn_toReal ?_).2 ?_
    · intro y hy
      simp
    · simpa [effective_domain] using hf
  have hx : x ∈ interior (effective_domain (fun y ↦ (f y : EReal))) := by
    simp [effective_domain]
  rcases
      subdifferential_nonempty_at_interior_point
        (fun y ↦ (f y : EReal)) x hconvex hx with
    ⟨g, hg⟩
  exact ⟨LinearMap.toContinuousLinearMap g, by simpa [subdifferentialAt] using hg⟩

variable (f : E → EReal) (X : Set E)

/-- The continuous-dual subdifferential of a convex extended-real-valued function on a
finite-dimensional real normed space is nonempty at every interior point of its effective domain. -/
lemma strongDualSubdifferential_nonempty_at_interior_point
    (hconvex : is_convex_function f) {x : E} (hx : x ∈ interior (effective_domain f)) :
    Set.Nonempty (∂ₛ f(x)) := by
  -- Move from ordinary interior to the relative-interior theorem already available in Chapter 3.
  have hx_rel : x ∈ intrinsicInterior ℝ (effective_domain f) :=
    interior_subset_intrinsicInterior hx
  rcases subdifferential_nonempty_at_relativeInterior_point f x hconvex hx_rel with ⟨g, hg⟩
  -- Finite dimensionality upgrades the algebraic subgradient witness to the strong dual.
  exact ⟨LinearMap.toContinuousLinearMap g, by simpa using hg⟩

/-- The union of the continuous-dual subdifferentials of a convex extended-real-valued
function on a finite-dimensional real normed space over a nonempty subset of the effective-domain
interior is nonempty. -/
theorem subdifferential_biUnion_nonempty_of_nonempty_subset_interior
    (hconvex : is_convex_function f) (hX_nonempty : X.Nonempty)
    (hX_subset : X ⊆ interior (effective_domain f)) :
    Set.Nonempty (⋃ x ∈ X, ∂ₛ f(x)) := by
  -- Pick one point of `X` and one strong-dual subgradient at that interior point.
  rcases hX_nonempty with ⟨x, hxX⟩
  rcases
      strongDualSubdifferential_nonempty_at_interior_point
        (f := f) hconvex (hX_subset hxX) with
    ⟨g, hg⟩
  refine ⟨g, ?_⟩
  refine Set.mem_iUnion.2 ⟨x, ?_⟩
  refine Set.mem_iUnion.2 ⟨hxX, ?_⟩
  exact hg

end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A convex extended-real-valued function is subdifferentiable throughout any set contained in the interior of its effective domain. -/
theorem subset_subdifferential_domain_of_subset_interior_effective_domain
    (f : E → EReal) (C : Set E) (hf_convex : is_convex_function f)
    (hC : C ⊆ interior (effective_domain f)) :
    C ⊆ subdifferential_domain f := by
  intro x hxC
  rw [mem_subdifferential_domain]
  exact subdifferential_nonempty_at_interior_point f x hf_convex (hC hxC)


end

namespace ReasLib.Analysis.Convex

open scoped BigOperators

variable {n : ℕ}

/-- `Pi.single i t` is the scalar multiple of the `i`-th coordinate
singleton of weight `1`. -/
private lemma single_eq_smul_one
    (i : Fin n)
    (t : ℝ) :
    Pi.single i t = t • Pi.single i (1 : ℝ) := by
  simpa only [smul_eq_mul, mul_one] using
    (Pi.single_smul (f := fun _ : Fin n ↦ ℝ) i t (1 : ℝ))

/-- A continuous linear functional on `Fin n → ℝ` is determined by its
values on the coordinate singletons `Pi.single i 1`. -/
private lemma apply_eq_sum_single_mul
    (ℓ : (Fin n → ℝ) →L[ℝ] ℝ)
    (y : Fin n → ℝ) :
    ℓ y = ∑ i, ℓ (Pi.single i 1) * y i := by
  calc
    ℓ y = ∑ i, ℓ (Pi.single i (y i)) :=
      (ContinuousLinearMap.sum_comp_single ℝ (fun _ : Fin n ↦ ℝ) ℓ y).symm
    _ = ∑ i, ℓ (Pi.single i 1) * y i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [single_eq_smul_one, map_smul, smul_eq_mul, mul_comm]

/-- A supporting affine functional with negative scalar coefficient on the
epigraph produces a whole-space subgradient. -/
private lemma exists_subgradient_of_negative_support
    {g : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ}
    (ℓ : (Fin n → ℝ) →L[ℝ] ℝ)
    {a : ℝ}
    (ha : a < 0)
    (hsupport : ∀ y : Fin n → ℝ, ℓ y + a * g y ≤ ℓ x + a * g x) :
    ∃ s : Fin n → ℝ, is_subgradient_on g Set.univ x s := by
  let b : ℝ := (-a)⁻¹
  let s : Fin n → ℝ := fun i ↦ b * ℓ (Pi.single i 1)
  have hb : 0 < b := by
    have hneg : 0 < -a := by
      linarith
    dsimp [b]
    exact inv_pos.2 hneg
  have hsum (z : Fin n → ℝ) : ∑ i, s i * z i = b * ℓ z := by
    -- Factor the common scalar `b` out of the coordinate expansion of `ℓ`.
    calc
      ∑ i, s i * z i = ∑ i, b * (ℓ (Pi.single i 1) * z i) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        dsimp [s]
        rw [mul_assoc]
      _ = b * ∑ i, ℓ (Pi.single i 1) * z i := by
        rw [Finset.mul_sum]
      _ = b * ℓ z := by
        rw [apply_eq_sum_single_mul]
  refine ⟨s, is_subgradient_on_univ_of_ineq ?_⟩
  intro y
  -- Rearrange the supporting-functional inequality into the standard subgradient bound.
  have hscaled : ℓ y - ℓ x ≤ (-a) * (g y - g x) := by
    nlinarith only [hsupport y]
  have hdiv : b * (ℓ y - ℓ x) ≤ g y - g x := by
    have hmul := mul_le_mul_of_nonneg_left hscaled (le_of_lt hb)
    have hnegane : (-a) ≠ 0 := by
      linarith
    have hcancel : b * (-a) = 1 := by
      dsimp [b]
      exact inv_mul_cancel₀ hnegane
    calc
      b * (ℓ y - ℓ x) ≤ b * ((-a) * (g y - g x)) := hmul
      _ = (b * (-a)) * (g y - g x) := by
        rw [mul_assoc]
      _ = g y - g x := by
        rw [hcancel, one_mul]
  have hsumSub : ∑ i, s i * (y i - x i) = b * (ℓ y - ℓ x) := by
    calc
      ∑ i, s i * (y i - x i) = b * ℓ (y - x) := by
        simpa using hsum (y - x)
      _ = b * (ℓ y - ℓ x) := by
        rw [ℓ.map_sub]
  have : g x + b * (ℓ y - ℓ x) ≤ g y := by
    linarith
  simpa [hsumSub] using this

/-- A continuous linear functional on `((Fin n → ℝ) × ℝ)` splits into its
horizontal linear part and its scalar coefficient on the final coordinate. -/
private lemma apply_prod_eq_horizontal_add_vertical
    (f : ((Fin n → ℝ) × ℝ) →L[ℝ] ℝ)
    (y : Fin n → ℝ)
    (t : ℝ) :
    f (y, t) =
      (f.comp (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ)) y + f (0, 1) * t := by
  have hsplit := (f.comp_inl_add_comp_inr (y, t)).symm
  change f (y, t) = (f.comp (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ)) y +
    f (0, t) at hsplit
  rw [hsplit]
  rw [show ((0 : Fin n → ℝ), t) = t • ((0 : Fin n → ℝ), (1 : ℝ)) by simp,
    map_smul, smul_eq_mul, mul_comm t]

/-- A continuous linear functional that is maximized at `x` along both
`x + y` and `x - y` must vanish identically. -/
private lemma eq_zero_of_add_le_and_sub_le
    (ℓ : (Fin n → ℝ) →L[ℝ] ℝ)
    (x : Fin n → ℝ)
    (hplus : ∀ y : Fin n → ℝ, ℓ (x + y) ≤ ℓ x)
    (hminus : ∀ y : Fin n → ℝ, ℓ (x - y) ≤ ℓ x) :
    ℓ = 0 := by
  apply ContinuousLinearMap.ext
  intro y
  change ℓ y = 0
  -- Compare the support inequalities at `x + y` and `x - y` to force `ℓ y = 0`.
  have hplusLinear := hplus y
  have hminusLinear := hminus y
  have hy_nonpos : ℓ y ≤ 0 := by
    rw [ℓ.map_add] at hplusLinear
    linarith
  have hy_nonneg : 0 ≤ ℓ y := by
    rw [ℓ.map_sub] at hminusLinear
    linarith
  exact le_antisymm hy_nonpos hy_nonneg

/-- A nonzero supporting functional for the graph of `g` over the whole space must have a
nonzero scalar coefficient on the final coordinate. -/
private lemma vertical_coeff_ne_zero_of_graph_support
    {g : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ}
    (f : ((Fin n → ℝ) × ℝ) →L[ℝ] ℝ)
    (hfne : f ≠ 0)
    (hgraph : ∀ y : Fin n → ℝ, f (y, g y) ≤ f (x, g x)) :
    f (0, 1) ≠ 0 := by
  let ℓ : (Fin n → ℝ) →L[ℝ] ℝ := f.comp (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ)
  intro ha0
  have hplus : ∀ y : Fin n → ℝ, ℓ (x + y) ≤ ℓ x := by
    intro y
    -- Rewrite graph support through the normalized product-functional coordinates.
    have hy := hgraph (x + y)
    rw [apply_prod_eq_horizontal_add_vertical f (x + y) (g (x + y)),
      apply_prod_eq_horizontal_add_vertical f x (g x), ha0] at hy
    simpa only [zero_mul, add_zero, ℓ] using hy
  have hminus : ∀ y : Fin n → ℝ, ℓ (x - y) ≤ ℓ x := by
    intro y
    -- The same normalization handles the `x - y` graph point.
    have hy := hgraph (x - y)
    rw [apply_prod_eq_horizontal_add_vertical f (x - y) (g (x - y)),
      apply_prod_eq_horizontal_add_vertical f x (g x), ha0] at hy
    simpa only [zero_mul, add_zero, ℓ] using hy
  have hℓzero : ℓ = 0 :=
    eq_zero_of_add_le_and_sub_le ℓ x hplus hminus
  have hℓzero_apply (y : Fin n → ℝ) : ℓ y = 0 := by
    simpa using congrArg (fun m : (Fin n → ℝ) →L[ℝ] ℝ => m y) hℓzero
  have hfzero : f = 0 := by
    apply ContinuousLinearMap.ext
    rintro ⟨y, t⟩
    -- Once the horizontal part and scalar coefficient vanish, the separator is zero.
    rw [apply_prod_eq_horizontal_add_vertical f y t]
    change ℓ y + f (0, 1) * t = 0
    simp only [ha0, hℓzero_apply y, zero_mul, add_zero]
  exact hfne hfzero

/-- A real-valued convex function on the whole coordinate space `ℝ^n` has a
coordinate subgradient at every point. -/
theorem _root_.ConvexOn.exists_is_subgradient_on_univ
    (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (hconvex : ConvexOn ℝ Set.univ g) :
    ∃ s : Fin n → ℝ, is_subgradient_on g Set.univ x s := by
  let A : Set ((Fin n → ℝ) × ℝ) := {p | g p.1 ≤ p.2}
  have hAconvex : Convex ℝ A := by
    simpa [A] using hconvex.convex_epigraph
  have hgraph_mem (y : Fin n → ℝ) : (y, g y) ∈ A := by
    change g y ≤ g y
    exact le_rfl
  have hxA : (x, g x) ∉ interior A := by
    intro hx
    have hx' : (x, g x) ∈ interior
        {p : (Fin n → ℝ) × ℝ | p.1 ∈ Set.univ ∧ g p.1 ≤ p.2} := by
      simpa [A] using hx
    have hstrict : (x, g x) ∈
        {p : (Fin n → ℝ) × ℝ | p.1 ∈ Set.univ ∧ g p.1 < p.2} :=
      interior_epigraph_subset_strict_epigraph hx'
    exact lt_irrefl (g x) hstrict.2
  obtain ⟨f, hfne, hsupport⟩ :=
    supporting_hyperplane_of_not_mem_interior ⟨(x, g x), hgraph_mem x⟩ hAconvex hxA
  let ℓ : (Fin n → ℝ) →L[ℝ] ℝ := f.comp (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ)
  let a : ℝ := f (0, 1)
  have ha_nonpos : a ≤ 0 := by
    have hpoint : (x, g x + 1) ∈ A := by simp [A]
    have hraw := hsupport (x, g x + 1) hpoint
    rw [apply_prod_eq_horizontal_add_vertical f x (g x + 1),
      apply_prod_eq_horizontal_add_vertical f x (g x)] at hraw
    have h : ℓ x + a * (g x + 1) ≤ ℓ x + a * g x := by
      exact hraw
    rw [mul_add, mul_one] at h
    linarith only [h]
  have hgraph (y : Fin n → ℝ) : f (y, g y) ≤ f (x, g x) :=
    hsupport (y, g y) (hgraph_mem y)
  have ha_ne : a ≠ 0 := vertical_coeff_ne_zero_of_graph_support f hfne hgraph
  refine exists_subgradient_of_negative_support ℓ (lt_of_le_of_ne ha_nonpos ha_ne) ?_
  intro y
  have hy := hgraph y
  rw [apply_prod_eq_horizontal_add_vertical f y (g y),
    apply_prod_eq_horizontal_add_vertical f x (g x)] at hy
  exact hy

end ReasLib.Analysis.Convex
