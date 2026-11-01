module

public import ReasLib.Data.EReal.FiniteSum
public import ReasLib.Analysis.Convex.SeparableSum
public import ReasLib.Analysis.Optimization.SeparableProximal
public import ReasLib.Optimization.Proximal.Separable

@[expose] public section

open scoped BigOperators

universe u v

noncomputable section

section SeparableSum

variable {ι : Type v} [Fintype ι]
variable {E : ι → Type u}

#check (separableSum : (∀ i, E i → EReal) → ((i : ι) → E i) → EReal)

#check (separableSum_apply : ∀ (f : ∀ i, E i → EReal) (x : (i : ι) → E i),
    separableSum f x = ∑ i, f i (x i))

#check (PiLp.separableSum : (∀ i, E i → EReal) → PiLp (2 : ENNReal) E → EReal)

#check (PiLp.separableSum_apply : ∀ (f : ∀ i, E i → EReal) (x : PiLp (2 : ENNReal) E),
    PiLp.separableSum f x = ∑ i, f i (x i))

end SeparableSum

section PiLpSeparableSumRegularity

variable {ι : Type v} [Fintype ι]
variable {E : ι → Type u}
variable [∀ i, NormedAddCommGroup (E i)]
variable [∀ i, InnerProductSpace ℝ (E i)]
variable [∀ i, CompleteSpace (E i)]

#check (PiLp.instIsProperExtendedRealFunctionSeparableSum : ∀ (f : ∀ i, E i → EReal) [IsProperExtendedRealFunction (_root_.separableSum f)],
    IsProperExtendedRealFunction (PiLp.separableSum f))

#check (PiLp.instFactLowerSemicontinuousSeparableSum : ∀ (f : ∀ i, E i → EReal) [Fact (LowerSemicontinuous (_root_.separableSum f))],
    Fact (LowerSemicontinuous (PiLp.separableSum f)))

#check (PiLp.instFactIsConvexFunctionSeparableSum : ∀ (f : ∀ i, E i → EReal) [Fact (is_convex_function (_root_.separableSum f))],
    Fact (is_convex_function (PiLp.separableSum f)))

end PiLpSeparableSumRegularity

#check (ereal_coe_sum : ∀ {κ : Type*} (s : Finset κ) (φ : κ → ℝ),
    (((∑ i ∈ s, φ i : ℝ) : EReal)) = ∑ i ∈ s, ((φ i : ℝ) : EReal))

#check (ereal_sum_lt_top : ∀ {κ : Type*} (s : Finset κ) (φ : κ → EReal)
    (hφ : ∀ i ∈ s, φ i < ⊤),
    (∑ i ∈ s, φ i) < ⊤)

/-- A finite sum of extended-real values avoids bottom whenever each summand avoids bottom. -/
lemma ereal_sum_ne_bot {κ : Type*} (s : Finset κ) (φ : κ → EReal)
    (hφ : ∀ i ∈ s, φ i ≠ ⊥) :
    (∑ i ∈ s, φ i) ≠ ⊥ := by
  exact finset_sum_ne_bot_of_forall_neBot (fun i (_ : Unit) ↦ φ i) s
    (fun i hi _ ↦ hφ i hi) ()

section SeparableProx

variable {ι : Type v} [Fintype ι]
variable {E : ι → Type u}
variable [∀ i, NormedAddCommGroup (E i)]

#check (separable_proximal_objective_eq_sum_coordinate_objectives : ∀ (f : ∀ i, E i → EReal) (x y : PiLp (2 : ENNReal) E),
    proximal_objective (PiLp.separableSum f) x y =
      ∑ i, proximal_objective (f i) (x i) (y i))

#check (separableSum_proper : ∀ (f : ∀ i, E i → EReal)
    (hf_proper : ∀ i, IsProperExtendedRealFunction (f i)),
    IsProperExtendedRealFunction (separableSum f))

#check (instIsProperExtendedRealFunctionSeparableSum : ∀ (f : ∀ i, E i → EReal) [∀ i, IsProperExtendedRealFunction (f i)],
    IsProperExtendedRealFunction (separableSum f))

#check (coordinate_objective_lt_top_of_isMinOn_separable : ∀ (f : ∀ i, E i → EReal) (hf_proper : ∀ i, IsProperExtendedRealFunction (f i))
    (x y : PiLp (2 : ENNReal) E)
    (hy : IsMinOn (proximal_objective (PiLp.separableSum f) x) Set.univ y) (i : ι),
    proximal_objective (f i) (x i) (y i) < ⊤)

#check (isMinOn_proximal_objective_separable_iff : ∀ (f : ∀ i, E i → EReal) (hf_proper : ∀ i, IsProperExtendedRealFunction (f i))
    (x y : PiLp (2 : ENNReal) E),
    IsMinOn (proximal_objective (PiLp.separableSum f) x) Set.univ y ↔
      ∀ i, IsMinOn (proximal_objective (f i) (x i)) Set.univ (y i))

/- Theorem 6.6: the proximal set of a proper separable sum on a finite L² product
is the product of the coordinate proximal sets. -/
#check (prox_separableSum_eq_coordinatewise : ∀ (f : ∀ i, E i → EReal) (hf_proper : ∀ i, IsProperExtendedRealFunction (f i))
    (x : PiLp (2 : ENNReal) E),
    prox[PiLp.separableSum f] x = {y : PiLp (2 : ENNReal) E | ∀ i, y i ∈ prox[f i] (x i)})

#check (mem_prox_separableSum_iff : ∀ {f : ∀ i, E i → EReal} (hf_proper : ∀ i, IsProperExtendedRealFunction (f i))
    {x y : PiLp (2 : ENNReal) E},
    y ∈ prox[PiLp.separableSum f] x ↔ ∀ i, y i ∈ prox[f i] (x i))

end SeparableProx
