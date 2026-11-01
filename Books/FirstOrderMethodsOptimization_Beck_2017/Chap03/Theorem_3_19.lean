import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_2
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_9
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_10
import ReasLib.Analysis.Convex.SubdifferentialAffine
import ReasLib.Analysis.Convex.Subdifferential.Affine

universe u v

section

variable {V : Type u} {E : Type v}
variable [AddCommGroup V] [Module ℝ V]
variable [AddCommGroup E] [Module ℝ E]

/- Helper for Theorem 3.19: weak affine transformation rule of subdifferential calculus. For
`h = f ∘ φ`, every subgradient of `f` at `φ x` pulls back along the linear part of `φ` to a
subgradient of `h` at `x`; the convex/proper standing assumptions from the textbook setting are
not needed for this owner-level inclusion statement itself. Specializing to `φ y = A y + b`
recovers the textbook notation `Aᵀ (∂ f(A x + b)) ⊆ ∂ h(x)`. -/
#check (_root_.subdifferential_precompose_affineMap_subset :
    ∀ (f : E → EReal) (φ : V →ᵃ[ℝ] E) (x : V),
    φ.linear.dualMap '' ∂ f(φ x) ⊆
      ∂ (fun y ↦ f (φ y))(x))

end

section

variable {V : Type u} {E : Type v}
variable [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Helper for Theorem 3.19: affine precomposition pulls the finite domain back by set preimage. -/
#check (_root_.finite_domain_precompose_affineMap_eq_preimage :
    ∀ (f : E → EReal) (φ : V →ᵃ[ℝ] E),
    finite_domain (fun y ↦ f (φ y)) = φ ⁻¹' finite_domain f)

end

section

variable {V : Type u} {E : Type v}
variable [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Helper for Theorem 3.19: interior finite-domain membership pulls back along affine
precomposition. -/
#check (_root_.mem_interior_finiteDomain_precompose_affineMap :
    ∀ (f : E → EReal) (φ : V →ᵃ[ℝ] E) (x : V)
    (hφx : φ x ∈ interior (finite_domain f)),
    x ∈ interior (finite_domain (fun y ↦ f (φ y))))

end

section

variable {V : Type u} {E : Type v}
variable [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Helper for Theorem 3.19: directional derivatives commute with affine precomposition after
transporting the direction through the linear part. -/
#check (_root_.directional_derivative_precompose_affineMap :
    ∀ (f : E → EReal) (φ : V →ᵃ[ℝ] E) (x d : V),
    directional_derivative (fun y ↦ f (φ y)) x d =
      directional_derivative f (φ x) (φ.linear d))

end

section

variable {V : Type u} {E : Type v}
variable [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Helper for Theorem 3.19: a subgradient of `f ∘ φ` at `x` annihilates the kernel of the linear
part of `φ`. -/
#check (_root_.subgradient_precompose_affineMap_mem_dualAnnihilator :
    ∀ (f : E → EReal) (φ : V →ᵃ[ℝ] E) (x : V)
    (hconvex : is_convex_function f)
    (hφx : φ x ∈ interior (finite_domain f))
    {g : Module.Dual ℝ V}
    (hg : g ∈ ∂(fun y ↦ f (φ y))(x)),
    g ∈ φ.linear.ker.dualAnnihilator)

/- Helper for Theorem 3.19: every subgradient of `f ∘ φ` is pointwise dominated by the
directional derivative of `f` along the transported direction. -/
#check (_root_.subgradient_precompose_affineMap_le_targetDirectionalDerivative :
    ∀ (f : E → EReal) (φ : V →ᵃ[ℝ] E) (x : V)
    (hconvex : is_convex_function f)
    (hφx : φ x ∈ interior (finite_domain f))
    {g : Module.Dual ℝ V}
    (hg : g ∈ ∂(fun y ↦ f (φ y))(x)) (v : V),
    g v ≤ (directional_derivative f (φ x) (φ.linear v)).toReal)

/- Theorem 3.19: affine transformation rule of subdifferential calculus. If
`f` is convex and `φ x ∈ interior (finite_domain f)`, then the subdifferential of
`h = f ∘ φ` at `x` is exactly the pullback of the subdifferential of `f` at `φ x` along the
linear part of `φ`; the interior finite-domain hypothesis for `h` is the affine-preimage
consequence of the displayed assumption. Specializing to `φ y = A y + b` recovers the textbook
notation `∂ h(x) = Aᵀ (∂ f(A x + b))`. -/
#check (_root_.subdifferential_precompose_affineMap_eq :
    ∀ (f : E → EReal) (φ : V →ᵃ[ℝ] E) (x : V)
    (hconvex : is_convex_function f)
    (hφx : φ x ∈ interior (finite_domain f)),
    ∂ (fun y ↦ f (φ y))(x) =
      φ.linear.dualMap '' ∂ f(φ x))

end
