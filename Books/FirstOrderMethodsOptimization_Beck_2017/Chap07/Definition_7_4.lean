import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_1
import ReasLib.Analysis.FunctionSymmetry.NormDependent

universe u

section

variable {E : Type u} [NormedAddCommGroup E]

#check (Function.IsNormDependent : (E → EReal) → Prop)

/- Definition 7.4: a function is norm-dependent exactly when it admits a proper scalar profile
that equals `⊤` on negative arguments and recovers the function by composition with the norm. -/
#check (Function.isNormDependent_iff_exists_profile :
  ∀ f : E → EReal, Function.IsNormDependent f ↔
    ∃ g : ℝ → EReal, IsProperExtendedRealFunction g ∧
      (∀ t : ℝ, t < 0 → g t = ⊤) ∧ f = g ∘ norm)

#check (Function.IsNormDependent.zero_instance :
  Function.IsNormDependent (fun _ : E ↦ (0 : EReal)))

end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]

#check (Function.IsNormDependent.isProper :
  ∀ {f : E → EReal}, Function.IsNormDependent f → IsProperExtendedRealFunction f)

#check (Function.IsNormDependent.instIsProperExtendedRealFunction :
  ∀ (f : E → EReal) [Function.IsNormDependent f], IsProperExtendedRealFunction f)

end

section

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

#check (Matrix.orthogonalGroup.norm_toLp_smul :
  ∀ (A : Matrix.orthogonalGroup ι ℝ) (x : ι → ℝ),
    ‖WithLp.toLp 2 (A • x)‖ = ‖WithLp.toLp 2 x‖)

#check (Matrix.orthogonalGroup.exists_smul_single_norm :
  ∀ (i0 : ι) (x : EuclideanSpace ℝ ι),
    ∃ A : Matrix.orthogonalGroup ι ℝ,
      WithLp.toLp 2 (A • (Pi.single i0 ‖x‖ : ι → ℝ)) = x)

#check (Function.eq_of_same_norm_of_isSymmetricFunction :
  ∀ {f : EuclideanSpace ℝ ι → EReal} (i0 : ι),
    IsSymmetricFunction Set.univ (f ∘ WithLp.toLp 2) →
      ∀ {x y : EuclideanSpace ℝ ι}, ‖x‖ = ‖y‖ → f x = f y)

variable [Nonempty ι]

#check (Function.isNormDependent_iff_isSymmetricFunction :
  ∀ f : EuclideanSpace ℝ ι → EReal,
    Function.IsNormDependent f ↔ IsSymmetricFunction Set.univ (f ∘ WithLp.toLp 2))

end
