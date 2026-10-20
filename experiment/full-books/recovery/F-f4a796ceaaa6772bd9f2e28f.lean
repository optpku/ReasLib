import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_9
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_10
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_2
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_8
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Lemma_3_2
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Lemma_3_2_1
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_3
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_8
import Mathlib.Analysis.Convex.Cone.Extension
import ReasLib.Analysis.Convex.DirectionalDerivative
import ReasLib.Analysis.Convex.SubgradientDirectionalDerivative
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_f4a796ceaaa6772bd9f2e28f












                                                                               

universe u

open Filter
open scoped Topology

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
                                                                                                 
                                                                

lemma recovered_0
    {f : E → EReal} [IsProperExtendedRealFunction f] {x v : E}
    (hconvex : is_convex_function f) (hx : x ∈ interior (effective_domain f)) :
    directional_derivative f x v = ((directional_derivative f x v).toReal : EReal) := by
  first
  | exact _root_.directionalDerivative_eq_coe_toReal_at_interior_point
  | exact _root_.directionalDerivative_eq_coe_toReal_at_interior_point (f := f) (x := x) (v := v) (hconvex := hconvex) (hx := hx)
  | solve | apply _root_.directionalDerivative_eq_coe_toReal_at_interior_point <;> assumption
  | solve | symm; apply _root_.directionalDerivative_eq_coe_toReal_at_interior_point <;> assumption

#print axioms recovered_0
alias «directionalDerivative_eq_coe_toReal_at_interior_point» := recovered_0
omit [FiniteDimensional ℝ E] in
                                                                                           
                      

lemma recovered_1
    {f : E → EReal} [IsProperExtendedRealFunction f] {x u v : E}
    (hconvex : is_convex_function f) (hx : x ∈ interior (effective_domain f)) :
    (directional_derivative f x (u + v)).toReal ≤
      (directional_derivative f x u).toReal + (directional_derivative f x v).toReal := by
  first
  | exact _root_.directionalDerivativeToReal_add_le_at_interior_point
  | exact _root_.directionalDerivativeToReal_add_le_at_interior_point (f := f) (x := x) (u := u) (v := v) (hconvex := hconvex) (hx := hx)
  | solve | apply _root_.directionalDerivativeToReal_add_le_at_interior_point <;> assumption
  | solve | symm; apply _root_.directionalDerivativeToReal_add_le_at_interior_point <;> assumption

#print axioms recovered_1
alias «directionalDerivativeToReal_add_le_at_interior_point» := recovered_1
omit [FiniteDimensional ℝ E] in
                                                       
                                                                                         
               

lemma recovered_2
    {f : E → EReal} [IsProperExtendedRealFunction f] {x : E}
    (hconvex : is_convex_function f) (hx : x ∈ interior (effective_domain f)) :
    (∀ a : ℝ, 0 < a → ∀ v : E,
        (directional_derivative f x (a • v)).toReal =
          a * (directional_derivative f x v).toReal) ∧
      ∀ u v : E,
        (directional_derivative f x (u + v)).toReal ≤
          (directional_derivative f x u).toReal + (directional_derivative f x v).toReal := by
  first
  | exact _root_.directionalDerivativeToRealSublinear
  | exact _root_.directionalDerivativeToRealSublinear (f := f) (x := x) (hconvex := hconvex) (hx := hx)
  | solve | apply _root_.directionalDerivativeToRealSublinear <;> assumption
  | solve | symm; apply _root_.directionalDerivativeToRealSublinear <;> assumption

#print axioms recovered_2
alias «directionalDerivativeToRealSublinear» := recovered_2
omit [FiniteDimensional ℝ E] in
                                                                                                  
                                                   

lemma recovered_3
    {f : E → EReal} [IsProperExtendedRealFunction f] {x d : E}
    (hconvex : is_convex_function f) (hx : x ∈ interior (effective_domain f)) (hd : d ≠ 0) :
    ∃ g : Module.Dual ℝ E,
      (∀ v : E, g v ≤ (directional_derivative f x v).toReal) ∧
        ((g d : ℝ) : EReal) = directional_derivative f x d := by
  first
  | exact _root_.existsDominatedLinearFunctional_eqDirectionalDerivative
  | exact _root_.existsDominatedLinearFunctional_eqDirectionalDerivative (f := f) (x := x) (d := d) (hconvex := hconvex) (hx := hx) (hd := hd)
  | solve | apply _root_.existsDominatedLinearFunctional_eqDirectionalDerivative <;> assumption
  | solve | symm; apply _root_.existsDominatedLinearFunctional_eqDirectionalDerivative <;> assumption

#print axioms recovered_3
alias «existsDominatedLinearFunctional_eqDirectionalDerivative» := recovered_3
omit [FiniteDimensional ℝ E] in
                                                                                             
                                             

lemma recovered_4
    {f : E → EReal} [IsProperExtendedRealFunction f] {x : E}
    (hconvex : is_convex_function f) (hx : x ∈ interior (effective_domain f))
    {g : Module.Dual ℝ E}
    (hg_dom : ∀ v : E, g v ≤ (directional_derivative f x v).toReal) :
    g ∈ ∂f(x) := by
  first
  | exact _root_.dominatedLinearFunctional_memSubdifferential
  | exact _root_.dominatedLinearFunctional_memSubdifferential (f := f) (x := x) (hconvex := hconvex) (hx := hx) (g := g) (hg_dom := hg_dom)
  | solve | apply _root_.dominatedLinearFunctional_memSubdifferential <;> assumption
  | solve | symm; apply _root_.dominatedLinearFunctional_memSubdifferential <;> assumption

#print axioms recovered_4
alias «dominatedLinearFunctional_memSubdifferential» := recovered_4
omit [FiniteDimensional ℝ E] in
                                                                                            
              

lemma recovered_5
    {f : E → EReal} [IsProperExtendedRealFunction f] {x d : E}
    (hconvex : is_convex_function f) (hx : x ∈ interior (effective_domain f))
    {g : Module.Dual ℝ E} (hg : g ∈ ∂f(x)) :
    (g d : EReal) ≤ directional_derivative f x d := by
  let h_ne_bot : ∀ y, f y ≠ ⊥ := IsProperExtendedRealFunction.ne_bot
  have hxFinite : x ∈ interior (finite_domain f) := by
    simpa [finite_domain_eq_effective_domain h_ne_bot] using hx
  rcases exists_real_has_directional_derivative_at_of_convex_interior_point
      f x d hconvex hxFinite with
    ⟨ℓ, hℓ⟩
  have hquot :
      Tendsto (fun α : ℝ ↦ (f (x + α • d) - f x) / (α : EReal))
        (𝓝[>] (0 : ℝ)) (𝓝 ((ℓ : ℝ) : EReal)) := hℓ
  have hdom :
      ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ), x + α • d ∈ effective_domain f := by
    simpa [finite_domain_eq_effective_domain h_ne_bot] using
      eventuallyMemFiniteDomainAlong f x hxFinite d
  have hpos :
      ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ), 0 < α := by
    simpa [Set.mem_Ioi] using
      (eventually_mem_nhdsWithin :
        ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ), α ∈ Set.Ioi (0 : ℝ))
  rw [mem_subdifferential, is_subgradient_at_iff_forall_mem_effective_domain] at hg
  have hpointwise :
      ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ),
        (g d : EReal) ≤ (f (x + α • d) - f x) / (α : EReal) := by
    filter_upwards [hdom, hpos] with α hαdom hαpos
    have hsub :
        f x + (((α * g d : ℝ) : EReal)) ≤ f (x + α • d) := by
      simpa [map_smul, smul_eq_mul, ge_iff_le, add_comm, add_left_comm, add_assoc] using
        hg.2 (x + α • d) hαdom
    have hx_top : f x ≠ ⊤ := (mem_effective_domain.mp (interior_subset hx)).ne
    have hmule :
        (((α * g d : ℝ) : EReal)) ≤ f (x + α • d) - f x := by
      exact
        (EReal.le_sub_iff_add_le (Or.inl (h_ne_bot x)) (Or.inl hx_top)).2
          (by simpa [add_comm] using hsub)
    have hαE_pos : (0 : EReal) < (α : EReal) := by
      exact_mod_cast hαpos
    have hdiv :
        (g d : EReal) ≤ (f (x + α • d) - f x) / (α : EReal) := by
      rw [EReal.le_div_iff_mul_le hαE_pos (EReal.coe_ne_top α)]
      simpa [EReal.coe_mul, mul_comm] using hmule
    exact hdiv
  have hle :
      (g d : EReal) ≤ ((ℓ : ℝ) : EReal) :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hquot hpointwise
  calc
    (g d : EReal) ≤ ((ℓ : ℝ) : EReal) := hle
    _ = directional_derivative f x d := by
      symm
      exact directional_derivative_eq_of_has_directional_derivative_at hℓ
#print axioms recovered_5
alias «subgradientPairing_leDirectionalDerivative» := recovered_5

theorem recovered_6
    {f : E → EReal} [IsProperExtendedRealFunction f] {x d : E}
    (hconvex : is_convex_function f)
    (hx : x ∈ interior (effective_domain f)) :
    IsGreatest ((fun g : Module.Dual ℝ E ↦ (g d : EReal)) '' ∂f(x))
      (directional_derivative f x d) := by
  first
  | exact _root_.directional_derivative_isGreatest_subgradient_pairings_at_interior_point
  | exact _root_.directional_derivative_isGreatest_subgradient_pairings_at_interior_point (f := f) (x := x) (d := d) (hconvex := hconvex) (hx := hx)
  | solve | apply _root_.directional_derivative_isGreatest_subgradient_pairings_at_interior_point <;> assumption
  | solve | symm; apply _root_.directional_derivative_isGreatest_subgradient_pairings_at_interior_point <;> assumption

#print axioms recovered_6
alias «directional_derivative_isGreatest_subgradient_pairings_at_interior_point» := recovered_6

theorem recovered_7
    {f : E → EReal} [IsProperExtendedRealFunction f] {x d : E}
    (hconvex : is_convex_function f) (hx : x ∈ interior (effective_domain f))
    {g : Module.Dual ℝ E} (hg : g ∈ ∂f(x)) :
    (g d : EReal) ≤ directional_derivative f x d := by
  first
  | exact _root_.subgradient_pairing_le_directional_derivative_at_interior_point
  | exact _root_.subgradient_pairing_le_directional_derivative_at_interior_point (f := f) (x := x) (d := d) (hconvex := hconvex) (hx := hx) (g := g) (hg := hg)
  | solve | apply _root_.subgradient_pairing_le_directional_derivative_at_interior_point <;> assumption
  | solve | symm; apply _root_.subgradient_pairing_le_directional_derivative_at_interior_point <;> assumption

#print axioms recovered_7
alias «subgradient_pairing_le_directional_derivative_at_interior_point» := recovered_7

theorem recovered_8
    {f : E → EReal} [IsProperExtendedRealFunction f] {x d : E}
    (hconvex : is_convex_function f) (hx : x ∈ interior (effective_domain f)) :
    ∃ g ∈ ∂f(x), (g d : EReal) = directional_derivative f x d := by
  first
  | exact _root_.exists_subgradient_pairing_eq_directional_derivative_at_interior_point
  | exact _root_.exists_subgradient_pairing_eq_directional_derivative_at_interior_point (f := f) (x := x) (d := d) (hconvex := hconvex) (hx := hx)
  | solve | apply _root_.exists_subgradient_pairing_eq_directional_derivative_at_interior_point <;> assumption
  | solve | symm; apply _root_.exists_subgradient_pairing_eq_directional_derivative_at_interior_point <;> assumption

#print axioms recovered_8
alias «exists_subgradient_pairing_eq_directional_derivative_at_interior_point» := recovered_8
end



end Recovery_F_f4a796ceaaa6772bd9f2e28f
