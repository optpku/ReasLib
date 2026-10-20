module

public import ReasLib.Analysis.Convex.NegativeSqrt

@[expose] public section

#check (_root_.negative_sqrt_extension : ℝ → EReal)

/- Proposition 3.6.1: the extended-real function equals the negative square root on the
nonnegative ray and takes the value ⊤ on the negative ray. -/
#check (_root_.negative_sqrt_extension_apply :
  ∀ (x : ℝ), negative_sqrt_extension x =
    if 0 ≤ x then ((-Real.sqrt x : ℝ) : EReal) else ⊤)

#check (_root_.negative_sqrt_extension_of_nonneg :
  ∀ {x : ℝ}, 0 ≤ x → negative_sqrt_extension x = ((-Real.sqrt x : ℝ) : EReal))

#check (_root_.negative_sqrt_extension_of_neg :
  ∀ {x : ℝ}, x < 0 → negative_sqrt_extension x = ⊤)

#check (_root_.negative_sqrt_extension_effective_domain_eq :
  effective_domain negative_sqrt_extension = Set.Ici (0 : ℝ))

#check (_root_.mem_effective_domain_negative_sqrt_extension :
  ∀ (x : ℝ), x ∈ effective_domain negative_sqrt_extension ↔ 0 ≤ x)

#check (_root_.negativeSqrtExtension_neBotOnEffectiveDomain :
  ∀ x ∈ effective_domain negative_sqrt_extension, negative_sqrt_extension x ≠ ⊥)

#check (_root_.negativeSqrtExtension_toReal_eqOnIci :
  Set.EqOn (fun x ↦ (negative_sqrt_extension x).toReal) (fun x ↦ -Real.sqrt x)
    (Set.Ici (0 : ℝ)))

/- The original realDual_apply_eq_mul_applyOne identity g y = y * g 1 follows from
Dual.apply_one_mul_eq by symmetry and multiplication commutativity. -/
#check (Dual.apply_one_mul_eq :
  ∀ (g : Module.Dual ℝ ℝ) (y : ℝ), g 1 * y = g y)

/- Proposition 3.6.1 (1): the negative-square-root extension is convex. -/
#check (_root_.negative_sqrt_extension_is_convex_function :
  is_convex_function negative_sqrt_extension)

/- Proposition 3.6.1 (2): the algebraic subdifferential at zero is empty. -/
#check (_root_.negative_sqrt_extension_subdifferential_zero :
  ∂ negative_sqrt_extension(0) = ∅)
