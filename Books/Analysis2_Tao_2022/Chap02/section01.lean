module
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Sequences
public import ReasLib.Topology.Neighborhood

@[expose] public section

section Chap02
section Section01

section
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) (x0 : X)

/- Definition 2.1 (Continuous functions): (i) Continuity at a point is the canonical
predicate `ContinuousAt` for functions between metric spaces. -/
#check (ContinuousAt : (X → Y) → X → Prop)

/- Definition 2.1 (Continuous functions): (i) For every `ε > 0` there exists `δ > 0`
such that every `x ∈ X` with `dist x x0 < δ` satisfies `dist (f x) (f x0) < ε`.
The point `x` is universally quantified with the canonical implicit binder. -/
#check (Metric.continuousAt_iff :
  ContinuousAt f x0 ↔
    ∀ ε > 0, ∃ δ > 0, ∀ ⦃x : X⦄, dist x x0 < δ → dist (f x) (f x0) < ε)

/- Definition 2.1 (Continuous functions): (ii) Global continuity uses the canonical
predicate `Continuous`. -/
#check (Continuous : (X → Y) → Prop)

/- Definition 2.1 (Continuous functions): (ii) A function is continuous on `X` if and only if
it is continuous at every point. This proved equivalence identifies the canonical predicate
with the source's pointwise definition of global continuity. -/
#check (continuous_iff_continuousAt : Continuous f ↔ ∀ x : X, ContinuousAt f x)
end

section
variable {X : Type*} [TopologicalSpace X] (f : X → ℝ)

/- Proposition 2.1: Let `X` be a topological space and let `f : X → ℝ` be continuous. Define
`f^2 : X → ℝ` by `f^2 x := (f x)^2`. Then `f^2` is continuous. -/
#check (Continuous.pow (n := 2) : Continuous f → Continuous (fun x => (f x) ^ 2))
end

section
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) (x0 : X)

/- Theorem 2.1 (Continuity preserves convergence): (a) `f` is continuous at `x0` if and only if
(b) every sequence `x : ℕ → X` converging to `x0` has `fun n => f (x n)` converging to `f x0`. -/
#check (tendsto_nhds_iff_seq_tendsto (f := f) (a := x0) (b := f x0) :
  ContinuousAt f x0 ↔
    ∀ x : ℕ → X, Filter.Tendsto x Filter.atTop (nhds x0) →
      Filter.Tendsto (fun n => f (x n)) Filter.atTop (nhds (f x0)))

/- Theorem 2.1 (Continuity preserves convergence): (a) `f` is continuous at `x0` if and only if
(c) for every open set `V ⊆ Y` containing `f x0`, there exists an open set `U ⊆ X`
containing `x0` such that `f '' U ⊆ V`. -/
#check (continuousAt_iff_exists_open_image_subset f x0 :
  ContinuousAt f x0 ↔
    ∀ V : Set Y, IsOpen V → f x0 ∈ V →
      ∃ U : Set X, IsOpen U ∧ x0 ∈ U ∧ f '' U ⊆ V)
end

section
variable {X : Type*} [MetricSpace X] (E : Set X)

/- Proposition 2.2: Let `(X, d)` be a metric space and let `(E, d|_{E × E})` be a subspace of
`(X, d)`. The inclusion map `ι_{E → X} : E → X`, defined by `ι_{E → X}(x) = x`, is continuous. -/
#check (continuous_subtype_val : Continuous (Subtype.val : E → X))

end

section
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y)

/- Theorem 2.2: (a) `f` is continuous if and only if (b) every sequence `x` in `X` converging
to `x0` has `fun n => f (x n)` converging to `f x0`. The universal sequence and limit-point
binders are implicit and ordered as in `SeqContinuous`; both range over all their values. -/
#check (continuous_iff_seqContinuous :
  Continuous f ↔
    ∀ ⦃x : ℕ → X⦄ ⦃x0 : X⦄, Filter.Tendsto x Filter.atTop (nhds x0) →
      Filter.Tendsto (fun n => f (x n)) Filter.atTop (nhds (f x0)))

/- Theorem 2.2: (a) `f` is continuous if and only if (c) the preimage of every open set
`V ⊆ Y` is open in `X`. -/
#check (continuous_def :
  Continuous f ↔ ∀ V : Set Y, IsOpen V → IsOpen (f ⁻¹' V))

/- Theorem 2.2: (a) `f` is continuous if and only if (d) the preimage of every closed set
`F ⊆ Y` is closed in `X`. -/
#check (continuous_iff_isClosed :
  Continuous f ↔ ∀ F : Set Y, IsClosed F → IsClosed (f ⁻¹' F))
end

section
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) (E : Set X) (x0 : E)

/- Proposition 2.3: If `f : X → Y` is continuous at `x0 ∈ E`, then the restriction `f|_E`
is continuous at `x0`. Continuity of the subtype inclusion is supplied by its canonical theorem,
so the only premise is continuity of `f` at the original point. -/
#check (ContinuousAt.comp (f := (Subtype.val : E → X)) (g := f) (x := x0)
    (hf := continuousAt_subtype_val) :
  ContinuousAt f (x0 : X) → ContinuousAt (fun x : E => f x) x0)

/- Proposition 2.3: If `f` is continuous on `X`, then its restriction `f|_E` is continuous
on `E`, for every subset `E ⊆ X`. -/
#check (Pi.continuous_restrict_apply E :
  Continuous f → Continuous (fun x : E => f x))
end

section
variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
  (f : X → Y) (g : Y → Z) (x0 : X)

/- Theorem 2.3 (Continuity preserved by composition): (a) If `f` is continuous at `x0` and
`g` is continuous at `f x0`, then `g ∘ f` is continuous at `x0`. The canonical theorem takes
the same two continuity premises in the opposite order. -/
#check (ContinuousAt.comp :
  ContinuousAt g (f x0) → ContinuousAt f x0 → ContinuousAt (fun x => g (f x)) x0)

/- Theorem 2.3 (Continuity preserved by composition): (b) If `f` is continuous on `X` and
`g` is continuous on `Y`, then `g ∘ f` is continuous on `X`. The canonical theorem takes
the same two continuity premises in the opposite order. -/
#check (Continuous.comp :
  Continuous g → Continuous f → Continuous (fun x => g (f x)))
end

section
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) (E : Set Y)
  (hE : ∀ x, f x ∈ E) (x0 : X)

/- Proposition 2.4: Let `f : X → Y` be a function between metric spaces, and let `E ⊆ Y`
contain the image of `f`. Let `g : X → E` be the codomain restriction of `f` with `g x = f x`.
Then for any `x0 ∈ X`, `f` is continuous at `x0` iff `g` is continuous at `x0`.
The canonical equivalence below reverses the two sides and expresses the same two implications. -/
#check (continuousAt_codRestrict_iff hE :
  ContinuousAt (Set.codRestrict f E hE) x0 ↔ ContinuousAt f x0)
end

end Section01
end Chap02
