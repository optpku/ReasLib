module

public import ReasLib.Analysis.Convex.Subdifferential
public import ReasLib.Analysis.Convex.StrongDualSubdifferential
public import ReasLib.Analysis.Convex.EffectiveDomainInterior
public import ReasLib.Analysis.Convex.Separation
public import Mathlib.LinearAlgebra.Dual.Lemmas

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
