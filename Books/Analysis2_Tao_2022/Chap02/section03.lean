module

public import ReasLib.Topology.Compact.RealValued
public import ReasLib.Topology.UniformSpace.HeineCantor
public import ReasLib.Analysis.InnerProductSpace.EuclideanPlane

@[expose] public section

section Chap02
section Section03

/- Theorem 2.5: [Continuous maps preserve compactness] If `f : X → Y` is continuous between metric spaces and `K ⊆ X` is compact, then the image `f '' K` is compact. -/
#check (IsCompact.image :
  ∀ {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {K : Set X} {f : X → Y},
    IsCompact K → Continuous f → IsCompact (f '' K))

/- Proposition 2.15: [Maximum principle] Let `(X, d)` be a compact metric space and `f : X → ℝ`
continuous. (i) The function `f` is bounded on `X`. (ii) If `X ≠ ∅`, then there exist
`x_max, x_min : X` such that `f x_max` is a maximum and `f x_min` is a minimum of `f` on `X`. -/
#check (Continuous.bounded_and_exists_extrema :
  ∀ {X : Type*} [MetricSpace X] [CompactSpace X] {f : X → ℝ}, Continuous f →
    (∃ M : ℝ, ∀ x : X, |f x| ≤ M) ∧
      (Nonempty X → ∃ x_max x_min : X, (∀ x : X, f x ≤ f x_max) ∧
        (∀ x : X, f x_min ≤ f x)))

/- Definition 2.6: [Uniform continuity] Let `(X, d_X)` and `(Y, d_Y)` be metric spaces and
`f : X → Y`. The function `f` is uniformly continuous on `X` if for every `ε > 0` there exists
`δ > 0` such that for all `x, x' ∈ X`, `d_X x x' < δ → d_Y (f x) (f x') < ε`. -/
#check (UniformContinuous :
  ∀ {X Y : Type*} [MetricSpace X] [MetricSpace Y], (X → Y) → Prop)

/- Theorem 2.7: Let `(X, d_X)` and `(Y, d_Y)` be metric spaces and assume `X` is compact. For a
function `f : X → Y`, `f` is continuous on `X` if and only if `f` is uniformly continuous on `X`. -/
#check (CompactSpace.continuous_iff_uniformContinuous :
  ∀ {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X] {f : X → Y},
    Continuous f ↔ UniformContinuous f)

/- Proposition 2.16: If `f : X → Y` and `g : Y → Z` are uniformly continuous between metric
spaces, then `g ∘ f : X → Z` is uniformly continuous. -/
#check (UniformContinuous.comp :
  ∀ {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    {f : X → Y} {g : Y → Z},
    UniformContinuous g → UniformContinuous f → UniformContinuous (g ∘ f))

#check (EuclideanSpace.dist_fin_two_le_add :
  ∀ a b c d : ℝ,
    dist (!₂[a,b] : EuclideanSpace ℝ (Fin 2)) !₂[c,d] ≤ dist a c + dist b d)

/- Proposition 2.17: Let `(X, d_X)` be a metric space, and let `f, g : X → ℝ` be uniformly
continuous. Equip `ℝ²` with the standard metric
`d((a, b), (c, d)) = √((a - c)^2 + (b - d)^2)`. Define `(f, g) : X → ℝ²` by
`(f, g)(x) = (f x, g x)`. Then `(f, g)` is uniformly continuous. -/
#check (UniformContinuous.euclidean_pair :
  ∀ {X : Type*} [MetricSpace X] {f g : X → ℝ},
    UniformContinuous f → UniformContinuous g →
      UniformContinuous (fun x : X => !₂[f x, g x] : X → EuclideanSpace ℝ (Fin 2)))

#check (EuclideanSpace.coordAdd : EuclideanSpace ℝ (Fin 2) → ℝ)
#check (EuclideanSpace.coordSub : EuclideanSpace ℝ (Fin 2) → ℝ)
#check (EuclideanSpace.coordMul : EuclideanSpace ℝ (Fin 2) → ℝ)
#check (EuclideanSpace.uniformContinuous_coordAdd : UniformContinuous EuclideanSpace.coordAdd)
#check (EuclideanSpace.uniformContinuous_coordSub : UniformContinuous EuclideanSpace.coordSub)
#check (EuclideanSpace.not_uniformContinuous_coordMul : ¬ UniformContinuous EuclideanSpace.coordMul)

/- Proposition 2.18: On `ℝ²` with the Euclidean metric and `ℝ` with the usual metric, the maps
`a(x,y)=x+y` and `s(x,y)=x-y` are uniformly continuous, whereas `m(x,y)=x*y` is not uniformly
continuous. -/
public lemma uniformlyContinuous_add_sub_not_mul :
    UniformContinuous EuclideanSpace.coordAdd ∧ UniformContinuous EuclideanSpace.coordSub ∧
      ¬ UniformContinuous EuclideanSpace.coordMul :=
  ⟨EuclideanSpace.uniformContinuous_coordAdd, EuclideanSpace.uniformContinuous_coordSub,
    EuclideanSpace.not_uniformContinuous_coordMul⟩

/- Proposition 2.19: Let `(X, d)` be a metric space and let `f, g : X → ℝ` be uniformly
continuous. Then the functions `f + g` and `f - g` are uniformly continuous on `X`. -/
public theorem uniformlyContinuous_add_sub {X : Type*} [MetricSpace X] {f g : X → ℝ}
    (hf : UniformContinuous f) (hg : UniformContinuous g) :
    UniformContinuous (f + g) ∧ UniformContinuous (f - g) :=
  ⟨hf.add hg, hf.sub hg⟩

end Section03
end Chap02
