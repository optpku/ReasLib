module

public import ReasLib.Set.Graph
public import ReasLib.Analysis.Calculus.CriticalPoint
public import ReasLib.Analysis.Calculus.Implicit

@[expose] public section

/- The implicit-function datum uses the coordinate order `(x, f (x, y))`. -/
#check (IsContDiffImplicitAt.implicitFunctionData :
    ∀ {𝕜 : Type*} [RCLike 𝕜]
    {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G]
    {n : WithTop ℕ∞} {f : E × F → G} {f' : E × F →L[𝕜] G} {a : E × F}
    (h : IsContDiffImplicitAt n f f' a),
    ImplicitFunctionData 𝕜 (E × F) E G)

section
variable {n : ℕ} (f : (Fin n → ℝ) → ℝ)

/- Definition 6.16 (Graph of a function): for `f : ℝ^n → ℝ`, the graph of `f` is
the subset `{(x, f x) : x ∈ ℝ^n}` of `ℝ^(n+1)`. -/
#check (Set.range (fun x => Fin.snoc x (f x)) : Set (Fin (n + 1) → ℝ))

end

/- Definition 6.17 (Vertical line test): a subset `S ⊆ ℝ²` is the graph of some
function `f : ℝ → ℝ` if and only if for every `x : ℝ` there exists a unique
`y : ℝ` such that `(x, y) ∈ S`. -/
#check (ReasLib.exists_eq_range_graph_iff :
    ∀ (S : Set (ℝ × ℝ)),
    (∃ f : ℝ → ℝ, S = Set.range (fun x => (x, f x))) ↔
      ∀ x : ℝ, ∃! y : ℝ, (x, y) ∈ S)

section
variable (n : ℕ) (g : (Fin n → ℝ) → ℝ)

/- Definition 6.18 (Hypersurface defined by an equation): for g : ℝ^n → ℝ,
the hypersurface (level set) defined by g is Z(g) = {x ∈ ℝ^n | g x = 0}. -/
#check (Set.preimage g {0} : Set (Fin n → ℝ))

end

/- Definition 6.19 (Critical point): for a differentiable function
`f : ℝ^n → ℝ`, a point `x₀` is a critical point of `f` when `∇ f(x₀) = 0`.
In finite-dimensional coordinates, this is expressed as differentiability at `x₀`
and vanishing Fréchet derivative there. -/
#check (ReasLib.IsCriticalPoint ℝ :
    ∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x₀ : Fin n → ℝ),
    Prop)

#check (ReasLib.isCriticalPoint_iff ℝ :
    ∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x₀ : Fin n → ℝ),
      ReasLib.IsCriticalPoint ℝ f x₀ ↔ DifferentiableAt ℝ f x₀ ∧ fderiv ℝ f x₀ = 0)

/- The coordinate-direction derivative of a scalar function on `ℝ^n` within a set. -/
#check (ReasLib.partialDerivWithin :
    ∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ) (s : Set (Fin n → ℝ))
    (x : Fin n → ℝ) (i : Fin n),
    ℝ)

/- A scalar continuous linear map is bijective when its value at one is nonzero. -/
#check (ContinuousLinearMap.bijective_of_apply_one_ne_zero :
    ∀ (L : ℝ →L[ℝ] ℝ) (hL : L 1 ≠ 0),
    Function.Bijective L)

/- Theorem 6.11 (Implicit function theorem): in ambient coordinates
`(x', x_{n+1}) ∈ ℝ^(n+1)` (corresponding to the book's `ℝ^n` after reindexing), if
`E ⊆ ℝ^(n+1)` is open, `f` is continuously differentiable on `E`,
`f (y', yLast) = 0`, and `∂f/∂x_{n+1} (y', yLast) ≠ 0`, then there are open sets `U, V`
with `(y', yLast) ∈ V`, `y' ∈ U`, and a `C^1` function `g` whose graph over `U` cuts out
the zero set of `f` in `V`; moreover this `g` is unique on `U` and satisfies the usual
derivative quotient formula in each `x'`-direction. -/
#check (ReasLib.implicitFunctionTheorem :
    ∀ (n : ℕ)
    (E : Set (Fin (n + 1) → ℝ))
    (f : (Fin (n + 1) → ℝ) → ℝ)
    (y' : Fin n → ℝ)
    (yLast : ℝ)
    (hEopen : IsOpen E)
    (hf : ContDiffOn ℝ 1 f E)
    (hy : Fin.snoc y' yLast ∈ E)
    (hyZero : f (Fin.snoc y' yLast) = 0)
    (hpartial : ReasLib.partialDerivWithin f E (Fin.snoc y' yLast) (Fin.last n) ≠ 0),
    ∃ U : Set (Fin n → ℝ),
      IsOpen U ∧ y' ∈ U ∧
        ∃ V : Set (Fin (n + 1) → ℝ),
          IsOpen V ∧ Fin.snoc y' yLast ∈ V ∧ V ⊆ E ∧
            let A : ((Fin n → ℝ) → ℝ) → Prop := fun g =>
              g y' = yLast ∧
                {x | x ∈ V ∧ f x = 0} = (fun x' => Fin.snoc x' (g x')) '' U;
            let B : ((Fin n → ℝ) → ℝ) → Prop := fun g =>
              ContDiffOn ℝ 1 g U ∧
                ∀ x' ∈ U, ∀ j : Fin n,
                  ReasLib.partialDerivWithin g U x' j =
                    -(
                      ReasLib.partialDerivWithin f E (Fin.snoc x' (g x')) (Fin.castSucc j) /
                        ReasLib.partialDerivWithin f E (Fin.snoc x' (g x')) (Fin.last n)
                    );
            ∃ g : (Fin n → ℝ) → ℝ,
              A g ∧ B g ∧
                ∀ g2 : (Fin n → ℝ) → ℝ,
                  A g2 → ∀ x' ∈ U, g2 x' = g x')

/- Proposition 6.17 (Implicit differentiation for an implicit constraint):
in ambient coordinates with `m` free variables and one dependent coordinate, let `f` be
differentiable on `U` and `g` differentiable on the open set `V`. Suppose the graph of `g`
over `V` lies in `U` and satisfies `f (x, g x) = 0`. Then for every coordinate and every
point of `V` the coordinate chain-rule identity holds. Wherever the last partial of `f`
is nonzero, the corresponding partial of `g` is the negative ratio of the partials of `f`. -/
#check (ReasLib.implicitDifferentiationForImplicitConstraint :
    ∀ (m : ℕ)
    (U : Set (Fin (m + 1) → ℝ))
    (f : (Fin (m + 1) → ℝ) → ℝ)
    (V : Set (Fin m → ℝ))
    (g : (Fin m → ℝ) → ℝ)
    (hf : DifferentiableOn ℝ f U)
    (hVopen : IsOpen V)
    (hg : DifferentiableOn ℝ g V)
    (hgraph : ∀ x ∈ V, Fin.snoc x (g x) ∈ U)
    (hconstraint : ∀ x ∈ V, f (Fin.snoc x (g x)) = 0),
    (∀ j : Fin m, ∀ x ∈ V,
      ReasLib.partialDerivWithin f U (Fin.snoc x (g x)) (Fin.castSucc j) +
          ReasLib.partialDerivWithin f U (Fin.snoc x (g x)) (Fin.last m) *
            ReasLib.partialDerivWithin g V x j =
        0) ∧
      ∀ j : Fin m, ∀ x ∈ V,
        ReasLib.partialDerivWithin f U (Fin.snoc x (g x)) (Fin.last m) ≠ 0 →
          ReasLib.partialDerivWithin g V x j =
            -(ReasLib.partialDerivWithin f U (Fin.snoc x (g x)) (Fin.castSucc j)) /
              ReasLib.partialDerivWithin f U (Fin.snoc x (g x)) (Fin.last m))

/- Definition 6.20 (Regular level set as a local graph): with ambient coordinates
`ℝ^(m+1)` (so the book's ambient dimension parameter is `n = m + 1`), let
`f : ℝ^(m+1) → ℝ` be continuously differentiable and let `x₀` satisfy `f x₀ = 0`.
If some coordinate partial derivative of `f` at `x₀` is nonzero, then locally
near `x₀` the zero level set `{x | f x = 0}` is the graph of a differentiable
function `g : ℝ^m → ℝ`, matching the book's `ℝ^(n-1)` parameter space. -/
#check (ReasLib.regularLevelSetAsLocalGraph :
    ∀ (m : ℕ)
    (f : (Fin (m + 1) → ℝ) → ℝ)
    (x₀ : Fin (m + 1) → ℝ)
    (hf : ContDiff ℝ 1 f)
    (hx₀ : f x₀ = 0),
    (∃ j : Fin (m + 1), ReasLib.partialDerivWithin f Set.univ x₀ j ≠ 0) →
      ∃ j : Fin (m + 1),
        ReasLib.partialDerivWithin f Set.univ x₀ j ≠ 0 ∧
          ∃ U : Set (Fin m → ℝ),
            IsOpen U ∧
              ∃ W : Set (Fin (m + 1) → ℝ),
                IsOpen W ∧ x₀ ∈ W ∧
                  ∃ g : (Fin m → ℝ) → ℝ,
                    DifferentiableOn ℝ g U ∧
                      {x | x ∈ W ∧ f x = 0} = (fun x' => j.insertNth (g x') x') '' U)

end
