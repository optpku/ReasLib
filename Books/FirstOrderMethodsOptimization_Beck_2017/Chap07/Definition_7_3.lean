module

public import ReasLib.Analysis.FunctionSymmetry.AbsoluteSymmetry

@[expose] public section

variable {ι : Type*}

#check (Function.nnabs : (ι → ℝ) → ι → NNReal)

/- Definition 7.3: an extended-real-valued function on `ℝ^n` is absolutely symmetric when it is
invariant under coordinatewise absolute value. Here the domain is `ι → ℝ`, specializing to `ℝ^n`
when `ι = Fin n`. The primitive data are the identity `f x = f (|x|)` for every `x`.
The coordinatewise map `nnabs : (ι → ℝ) → (ι → ℝ≥0)` maps to the nonnegative cone, and the
factorization characterization below is derived from this invariance. For `ι = Fin n`, it is
factorization through the nonnegative orthant `ℝ_+^n`. -/
#check (Function.IsAbsolutelySymmetric : ((ι → ℝ) → EReal) → Prop)

#check (Function.nnabs_apply : ∀ (x : ι → ℝ) (i : ι),
  Function.nnabs x i = Real.nnabs (x i))

#check (Function.coe_nnabs : ∀ x : ι → ℝ,
  (fun i ↦ ((Function.nnabs x i : NNReal) : ℝ)) = |x|)

#check (Function.nnabs_abs : ∀ x : ι → ℝ,
  Function.nnabs (|x|) = Function.nnabs x)

#check (Function.isAbsolutelySymmetric_iff_exists_factor_through_nnabs : ∀ f : (ι → ℝ) → EReal,
  Function.IsAbsolutelySymmetric f ↔
    ∃ g : (ι → NNReal) → EReal, f = g ∘ Function.nnabs)

end
