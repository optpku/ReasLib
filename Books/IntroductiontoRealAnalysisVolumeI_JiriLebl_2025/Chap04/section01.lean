module


public import Mathlib.Analysis.Calculus.Deriv.Inv
public import ReasLib.Analysis.Calculus.DifferenceQuotient
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

section Chap04
section Section01

open Filter Topology

/- Definition 4.1.1: For an interval `I ⊆ ℝ`, a function `f : ℝ → ℝ`, and
`c ∈ I`, if the limit `L = lim_{x → c} (f x - f c) / (x - c)` exists, then `f`
is differentiable at `c`, `L` is the derivative `f' c`, and the quotient
`(f x - f c) / (x - c)` is the difference quotient. If the limit exists at
every `c ∈ I`, then `f` is differentiable on `I` and yields a derivative
function `f' : I → ℝ`. -/
#check (slope_def_field : ∀ (f : ℝ → ℝ) (c x : ℝ),
  slope f c x = (f x - f c) / (x - c))

#check (Real.DifferentiableAtOn : Set ℝ → (ℝ → ℝ) → ℝ → Prop)
#check (Real.derivativeAtOn : ∀ (I : Set ℝ) (f : ℝ → ℝ) (c : ℝ),
  Real.DifferentiableAtOn I f c → ℝ)
#check (Real.differentiableAtOn_iff_hasDerivAt :
  ∀ {I : Set ℝ} {f : ℝ → ℝ} {c : ℝ},
    Real.DifferentiableAtOn I f c ↔ c ∈ I ∧ ∃ L : ℝ, HasDerivAt f L c)
#check (Real.derivativeOn : ∀ (I : Set ℝ) (f : ℝ → ℝ),
  (∀ c ∈ I, Real.DifferentiableAtOn I f c) → I → ℝ)

/- Example 4.1.2: For `f x = x^2` on `ℝ`, the derivative at any `c` satisfies
`f' c = 2c`, since the difference quotient simplifies to `x + c` and its limit
as `x → c` is `2c`. -/
#check (hasDerivAt_pow : ∀ (n : ℕ) (c : ℝ),
  HasDerivAt (fun x : ℝ => x ^ n) ((n : ℝ) * c ^ (n - 1)) c)

example (c : ℝ) : HasDerivAt (fun x => x ^ 2) (2 * c) c := by
  -- Derivative of `x ↦ x` is `1`, so apply the product rule to `fun x ↦ x * x`.
  have h_id : HasDerivAt (fun x : ℝ => x) 1 c := by
    simpa using! (hasDerivAt_id c)
  simpa [pow_two, two_mul] using! h_id.mul h_id

section
variable (a b c : ℝ)

/- Example 4.1.3: For an affine function `f x = a * x + b` with real coefficients,
the difference quotient simplifies to `a`, so the derivative at any point `c` is
the constant slope `a`. -/
#check (HasDerivAt.add_const b (hasDerivAt_const_mul a) :
  HasDerivAt (fun x : ℝ => a * x + b) a c)

end

example (a b c : ℝ) :
    HasDerivAt (fun x => a * x + b) a c := by
  -- Derivative of the linear part is the constant slope `a`.
  have h_linear : HasDerivAt (fun x => a * x) a c := by
    simpa [mul_one] using (hasDerivAt_id c).const_mul a
  -- Adding a constant does not affect the derivative.
  simpa using h_linear.add_const b

section
variable {c : ℝ} (hc : 0 < c)

/- Example 4.1.4: The square-root function `f x = √x` is differentiable for
`x > 0`, and for each `c > 0` its derivative is `1 / (2√c)`. -/
#check (Real.hasDerivAt_sqrt (ne_of_gt hc) :
  HasDerivAt Real.sqrt (1 / (2 * Real.sqrt c)) c)

end

/- Example 4.1.5: The absolute-value function is not differentiable at the
origin, since the difference quotient is `1` for `x > 0` and `-1` for `x < 0`.
-/
#check (not_differentiableAt_abs_zero :
  ¬ DifferentiableAt ℝ (fun x : ℝ => |x|) 0)
#check (Real.slope_abs_zero_pos : ∀ {x : ℝ}, 0 < x →
  slope (fun x : ℝ => |x|) 0 x = 1)
#check (Real.slope_abs_zero_neg : ∀ {x : ℝ}, x < 0 →
  slope (fun x : ℝ => |x|) 0 x = -1)

section
variable {f : ℝ → ℝ} {c : ℝ} (h : DifferentiableAt ℝ f c)

/- Proposition 4.1.6: If a real function is differentiable at a point of an
interval, then it is continuous at that point. -/
#check (DifferentiableAt.continuousAt h : ContinuousAt f c)

end

section
variable {f : ℝ → ℝ} {c α : ℝ} (hf : DifferentiableAt ℝ f c)

/- Proposition 4.1.7 (Linearity): Let `I` be an interval and let `f g : ℝ → ℝ`
be differentiable at `c ∈ I`, with `α : ℝ`. (i) For `h x = α * f x`, the
derivative satisfies `deriv h c = α * deriv f c`. (ii) For `h x = f x + g x`,
the derivative satisfies `deriv h c = deriv f c + deriv g c`. -/
#check (HasDerivAt.const_mul α hf.hasDerivAt :
  HasDerivAt (fun x => α * f x) (α * deriv f c) c)

end

example {f : ℝ → ℝ} {c α : ℝ}
    (hf : DifferentiableAt ℝ f c) :
    DifferentiableAt ℝ (fun x => α * f x) c ∧
      deriv (fun x => α * f x) c = α * deriv f c := by
  classical
  have h :=
    (hf.hasDerivAt.const_mul α :
      HasDerivAt (fun x => α * f x) (α * deriv f c) c)
  exact ⟨h.differentiableAt, h.deriv⟩

section
variable {f g : ℝ → ℝ} {c : ℝ}
  (hf : DifferentiableAt ℝ f c) (hg : DifferentiableAt ℝ g c)

#check (HasDerivAt.add hf.hasDerivAt hg.hasDerivAt :
  HasDerivAt (fun x => f x + g x) (deriv f c + deriv g c) c)

end

example {f g : ℝ → ℝ} {c : ℝ}
    (hf : DifferentiableAt ℝ f c) (hg : DifferentiableAt ℝ g c) :
    DifferentiableAt ℝ (fun x => f x + g x) c ∧
      deriv (fun x => f x + g x) c = deriv f c + deriv g c := by
  classical
  have h :=
    (hf.hasDerivAt.add hg.hasDerivAt :
      HasDerivAt (fun x => f x + g x) (deriv f c + deriv g c) c)
  exact ⟨h.differentiableAt, h.deriv⟩

section
variable {I : Set ℝ} {f g : ℝ → ℝ} {c : ℝ}
  (_hc : c ∈ I) (hf : DifferentiableAt ℝ f c) (hg : DifferentiableAt ℝ g c)

/- Proposition 4.1.8 (Product rule): For an interval `I` and functions
`f g : ℝ → ℝ` differentiable at `c ∈ I`, the product `h x = f x * g x` is
differentiable at `c`, and its derivative satisfies
`deriv h c = f c * deriv g c + deriv f c * g c`. -/
#check (HasDerivAt.mul hf.hasDerivAt hg.hasDerivAt :
  HasDerivAt (fun x => f x * g x) (deriv f c * g c + f c * deriv g c) c)

end

example {I : Set ℝ} {f g : ℝ → ℝ} {c : ℝ}
    (_hc : c ∈ I) (hf : DifferentiableAt ℝ f c) (hg : DifferentiableAt ℝ g c) :
    DifferentiableAt ℝ (fun x => f x * g x) c ∧
      deriv (fun x => f x * g x) c =
        f c * deriv g c + deriv f c * g c := by
  classical
  have h :=
    (hf.hasDerivAt.mul hg.hasDerivAt :
      HasDerivAt (fun x => f x * g x) (deriv f c * g c + f c * deriv g c) c)
  refine ⟨h.differentiableAt, ?_⟩
  simpa [add_comm] using! h.deriv

section
variable {I : Set ℝ} {f g : ℝ → ℝ} {c : ℝ}
  (hc : c ∈ I) (hf : DifferentiableAt ℝ f c) (hg : DifferentiableAt ℝ g c)
  (hgnz : ∀ x ∈ I, g x ≠ 0)

/- Proposition 4.1.9 (Quotient rule): For an interval `I` and functions
`f g : ℝ → ℝ` differentiable at `c ∈ I`, with `g x ≠ 0` for all `x ∈ I`, the
quotient `h x = f x / g x` is differentiable at `c`, and its derivative
satisfies `deriv h c = (deriv f c * g c - f c * deriv g c) / (g c)^2`. -/
#check (HasDerivAt.div hf.hasDerivAt hg.hasDerivAt (hgnz c hc) :
  HasDerivAt (fun x => f x / g x)
    ((deriv f c * g c - f c * deriv g c) / (g c) ^ 2) c)

end

example {I : Set ℝ} {f g : ℝ → ℝ} {c : ℝ}
    (hc : c ∈ I) (hf : DifferentiableAt ℝ f c) (hg : DifferentiableAt ℝ g c)
    (hgnz : ∀ x ∈ I, g x ≠ 0) :
    DifferentiableAt ℝ (fun x => f x / g x) c ∧
      deriv (fun x => f x / g x) c =
        (deriv f c * g c - f c * deriv g c) / (g c) ^ 2 := by
  classical
  have hgnz' : g c ≠ 0 := hgnz c hc
  have h :
      HasDerivAt (fun x => f x / g x)
        ((deriv f c * g c - f c * deriv g c) / (g c) ^ 2) c := by
    simpa using! (hf.hasDerivAt.div hg.hasDerivAt hgnz')
  exact ⟨h.differentiableAt, h.deriv⟩

section
variable {f g : ℝ → ℝ} {c : ℝ}
  (hgd : DifferentiableAt ℝ g c) (hfd : DifferentiableAt ℝ f (g c))

/- Proposition 4.1.10 (Chain rule): Let `I₁, I₂` be intervals, with
`g : ℝ → ℝ` differentiable at `c ∈ I₁` and taking values in `I₂`, and
`f : ℝ → ℝ` differentiable at `g c`. If `h x = f (g x)`, then `h` is
differentiable at `c` with derivative `deriv f (g c) * deriv g c`. -/
#check (HasDerivAt.comp c hfd.hasDerivAt hgd.hasDerivAt :
  HasDerivAt (fun x => f (g x)) (deriv f (g c) * deriv g c) c)

end

example {f g : ℝ → ℝ} {c : ℝ}
    (hgd : DifferentiableAt ℝ g c) (hfd : DifferentiableAt ℝ f (g c)) :
    DifferentiableAt ℝ (fun x => f (g x)) c ∧
      deriv (fun x => f (g x)) c = deriv f (g c) * deriv g c := by
  classical
  have h := hfd.hasDerivAt.comp c hgd.hasDerivAt
  exact ⟨h.differentiableAt, h.deriv⟩

end Section01
end Chap04
