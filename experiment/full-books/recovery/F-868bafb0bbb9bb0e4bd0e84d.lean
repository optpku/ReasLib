import Lean
import Mathlib
import Analysis2_Tao_2022.Chap02.section02
import ReasLib.Analysis.MetricSpace.ProdSum
import ReasLib.Analysis.Order.LiminfLimsup
import ReasLib.Topology.Polynomial
import ReasLib.Topology.SeparateContinuity
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_868bafb0bbb9bb0e4bd0e84d



section Chap02
section Section02

open Filter

                                                                       
                                                                     
                    

def recovered_0 {X Y Z : Type*} (f : X → Y) (g : X → Z) : X → Y × Z :=
  fun x => (f x, g x)

                                                                
                                                                             
                                                                           
                                                      

theorem recovered_owner_equation_0 {X Y Z : Type*} (f : X → Y) (g : X → Z) : recovered_0 (X := X) (Y := Y) (Z := Z) (f := f) (g := g) = (_root_.Function.prod f g) := by rfl
#print axioms recovered_owner_equation_0
#print axioms recovered_0
abbrev pairing {X Y Z : Type*} (f : X → Y) (g : X → Z) : X → Y × Z :=
  fun x => (f x, g x)

                                                                
                                                                             
                                                                           
                                                      

lemma recovered_1 {X : Type*} [TopologicalSpace X]
    (f g : X → ℝ) :
    (∀ x0 : X, (ContinuousAt f x0 ∧ ContinuousAt g x0) ↔
        ContinuousAt (pairing f g) x0) ∧
      ((Continuous f ∧ Continuous g) ↔ Continuous (pairing f g)) := by
  constructor
  · intro x0
    constructor
    · intro h
      rcases h with ⟨hf, hg⟩
      change ContinuousAt (fun x : X => (f x, g x)) x0
      exact ContinuousAt.prodMk hf hg
    · intro hpair
      have hf : ContinuousAt (fun x : X => (pairing f g x).1) x0 :=
        ContinuousAt.fst hpair
      have hg : ContinuousAt (fun x : X => (pairing f g x).2) x0 :=
        ContinuousAt.snd hpair
      have hf' : ContinuousAt f x0 := by
        simpa [pairing] using hf
      have hg' : ContinuousAt g x0 := by
        simpa [pairing] using hg
      exact And.intro hf' hg'
  · constructor
    · intro h
      rcases h with ⟨hf, hg⟩
      change Continuous (fun x : X => (f x, g x))
      exact Continuous.prodMk hf hg
    · intro hpair
      have hf : Continuous (fun x : X => (pairing f g x).1) :=
        Continuous.fst hpair
      have hg : Continuous (fun x : X => (pairing f g x).2) :=
        Continuous.snd hpair
      have hf' : Continuous f := by
        simpa [pairing] using hf
      have hg' : Continuous g := by
        simpa [pairing] using hg
      exact And.intro hf' hg'

/-  Lemma 2.2: The functions `+`, `-`, `·`, `max`, and `min` on `ℝ × ℝ` are
continuous; the division function `(x,y) ↦ x / y` is continuous on
`ℝ × (ℝ \ {0})`; and for each `c : ℝ`, the function `m_c(x) = c * x` is
continuous. -/

#print axioms recovered_1
alias «continuousAt_and_continuous_pairing_iff» := recovered_1

lemma recovered_2 :
    Continuous (fun p : ℝ × ℝ => p.1 + p.2) ∧
      Continuous (fun p : ℝ × ℝ => p.1 - p.2) ∧
        Continuous (fun p : ℝ × ℝ => p.1 * p.2) ∧
          Continuous (fun p : ℝ × ℝ => max p.1 p.2) ∧
            Continuous (fun p : ℝ × ℝ => min p.1 p.2) ∧
              Continuous (fun p : ℝ × {y : ℝ // y ≠ 0} => p.1 / p.2) ∧
                (∀ c : ℝ, Continuous (fun x : ℝ => c * x)) := by
  first
  | exact _root_.continuous_real_operations_and_scalar_mul
  | solve | apply _root_.continuous_real_operations_and_scalar_mul <;> assumption
  | solve | symm; apply _root_.continuous_real_operations_and_scalar_mul <;> assumption

#print axioms recovered_2
alias «continuous_real_operations_and_scalar_mul» := recovered_2

lemma recovered_3 {X : Type*} [TopologicalSpace X]
    (c : ℝ) {f : X → ℝ} {x0 : X} (hf : ContinuousAt f x0) :
    ContinuousAt (fun x => c * f x) x0 := by
  first
  | exact _root_.ContinuousAt.const_mul
  | exact _root_.ContinuousAt.const_mul (X := X) (c := c) (f := f) (x0 := x0) (hf := hf)
  | solve | apply _root_.ContinuousAt.const_mul <;> assumption
  | solve | symm; apply _root_.ContinuousAt.const_mul <;> assumption

#print axioms recovered_3
alias «helperForTheorem_2_4_continuousAt_const_mul» := recovered_3

lemma recovered_4 {X : Type*} [TopologicalSpace X]
    (c : ℝ) {f : X → ℝ} (hf : Continuous f) :
    Continuous (fun x => c * f x) := by
  first
  | exact _root_.Continuous.const_mul
  | exact _root_.Continuous.const_mul (X := X) (c := c) (f := f) (hf := hf)
  | solve | apply _root_.Continuous.const_mul <;> assumption
  | solve | symm; apply _root_.Continuous.const_mul <;> assumption

#print axioms recovered_4
alias «helperForTheorem_2_4_continuous_const_mul» := recovered_4

lemma recovered_5 {X : Type*}
    [TopologicalSpace X] {f g : X → ℝ} {x0 : X} (hf : ContinuousAt f x0)
    (hg : ContinuousAt g x0) (hgnz : ∀ x, g x ≠ 0) :
    ContinuousAt (fun x => f x / g x) x0 := by
  have h0 : g x0 ≠ 0 := hgnz x0
  simpa using hf.div hg h0

/-  Theorem 2.4: (a) If `f` and `g` are continuous at `x0`, then `f + g`,
`f - g`, `f g`, `max f g`, `min f g`, and `c f` are continuous at `x0`, and if
`g(x) ≠ 0` for all `x`, then `f/g` is continuous at `x0`. (b) If `f` and `g`
are continuous, then the same operations are continuous, and if `g(x) ≠ 0` for
all `x`, then `f/g` is continuous. -/

#print axioms recovered_5
alias «helperForTheorem_2_4_continuousAt_div_of_forall_ne_zero» := recovered_5

theorem recovered_6 {X : Type*} [MetricSpace X]
    (f g : X → ℝ) (c : ℝ) (x0 : X) :
    ((ContinuousAt f x0 ∧ ContinuousAt g x0) →
        (ContinuousAt (fun x => f x + g x) x0 ∧
          ContinuousAt (fun x => f x - g x) x0 ∧
            ContinuousAt (fun x => f x * g x) x0 ∧
              ContinuousAt (fun x => max (f x) (g x)) x0 ∧
                ContinuousAt (fun x => min (f x) (g x)) x0 ∧
                  ContinuousAt (fun x => c * f x) x0 ∧
                    ((∀ x : X, g x ≠ 0) →
                      ContinuousAt (fun x => f x / g x) x0))) ∧
      ((Continuous f ∧ Continuous g) →
        (Continuous (fun x => f x + g x) ∧
          Continuous (fun x => f x - g x) ∧
            Continuous (fun x => f x * g x) ∧
              Continuous (fun x => max (f x) (g x)) ∧
              Continuous (fun x => min (f x) (g x)) ∧
                Continuous (fun x => c * f x) ∧
                    ((∀ x : X, g x ≠ 0) →
                      Continuous (fun x => f x / g x)))) := by
  first
  | exact _root_.continuous_operations_at_and_continuous
  | exact _root_.continuous_operations_at_and_continuous (X := X) (f := f) (g := g) (c := c) (x0 := x0)
  | solve | apply _root_.continuous_operations_at_and_continuous <;> assumption
  | solve | symm; apply _root_.continuous_operations_at_and_continuous <;> assumption

#print axioms recovered_6
alias «continuous_operations_at_and_continuous» := recovered_6

theorem recovered_7 {X : Type*} [MetricSpace X] (f : X → ℝ)
    (hf : Continuous f) : Continuous (fun x => |f x|) := by
  first
  | exact _root_.Continuous.abs
  | exact _root_.Continuous.abs (X := X) (f := f) (hf := hf)
  | solve | apply _root_.Continuous.abs <;> assumption
  | solve | symm; apply _root_.Continuous.abs <;> assumption

#print axioms recovered_7
alias «continuous_abs_comp» := recovered_7

theorem recovered_8 :
    (Continuous (fun p : ℝ × ℝ => p.1) ∧
        Continuous (fun p : ℝ × ℝ => p.2)) ∧
      (∀ {X : Type*} [MetricSpace X] {f : ℝ → X}, Continuous f →
        (Continuous (fun p : ℝ × ℝ => f p.1) ∧
          Continuous (fun p : ℝ × ℝ => f p.2))) := by
  first
  | exact _root_.continuous_projections_and_coordinate_comp
  | solve | apply _root_.continuous_projections_and_coordinate_comp <;> assumption
  | solve | symm; apply _root_.continuous_projections_and_coordinate_comp <;> assumption

#print axioms recovered_8
alias «continuous_projections_and_coordinate_comp» := recovered_8

lemma recovered_9
    (c0 : ℝ) (i j : ℕ) :
    Continuous (fun p : ℝ × ℝ => c0 * (p.1 ^ i) * (p.2 ^ j)) := by
  have hfst : Continuous (fun p : ℝ × ℝ => p.1 ^ i) :=
    (continuous_pow i).comp (continuous_fst : Continuous (fun p : ℝ × ℝ => p.1))
  have hsnd : Continuous (fun p : ℝ × ℝ => p.2 ^ j) :=
    (continuous_pow j).comp (continuous_snd : Continuous (fun p : ℝ × ℝ => p.2))
  exact (continuous_const.mul hfst).mul hsnd

/-  Helper for Proposition 2.8: continuity of the finite double sum defining `P`. -/

#print axioms recovered_9
alias «helperForProposition_2_8_continuous_monomial» := recovered_9

lemma recovered_10
    (n m : ℕ) (c : ℕ → ℕ → ℝ) :
    Continuous (fun p : ℝ × ℝ =>
      Finset.sum (Finset.range (n + 1)) fun i =>
        Finset.sum (Finset.range (m + 1)) fun j =>
          c i j * (p.1 ^ i) * (p.2 ^ j)) := by
  refine continuous_finset_sum (Finset.range (n + 1)) ?_
  intro i hi
  refine continuous_finset_sum (Finset.range (m + 1)) ?_
  intro j hj
  exact helperForProposition_2_8_continuous_monomial (c i j) i j

/-  Helper for Proposition 2.8: continuity after composing with a pair of continuous maps. -/

#print axioms recovered_10
alias «helperForProposition_2_8_continuous_double_sum» := recovered_10

lemma recovered_11
    {X : Type*} [MetricSpace X] {P : ℝ × ℝ → ℝ}
    (hP : Continuous P) {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => P (f x, g x)) := by
  first
  | exact _root_.Continuous.comp₂
  | exact _root_.Continuous.comp₂ (X := X) (P := P) (hP := hP) (f := f) (g := g) (hf := hf) (hg := hg)
  | solve | apply _root_.Continuous.comp₂ <;> assumption
  | solve | symm; apply _root_.Continuous.comp₂ <;> assumption

#print axioms recovered_11
alias «helperForProposition_2_8_continuous_comp» := recovered_11

theorem recovered_12
    (n m : ℕ) (c : ℕ → ℕ → ℝ) :
    let P : ℝ × ℝ → ℝ :=
        fun p =>
          Finset.sum (Finset.range (n + 1)) fun i =>
            Finset.sum (Finset.range (m + 1)) fun j =>
              c i j * (p.1 ^ i) * (p.2 ^ j)
    ;
    Continuous P ∧
      (∀ {X : Type*} [MetricSpace X] {f g : X → ℝ},
        Continuous f → Continuous g → Continuous (fun x => P (f x, g x))) := by
  first
  | exact _root_.continuous_polynomial_two_variables
  | exact _root_.continuous_polynomial_two_variables (n := n) (m := m) (c := c)
  | solve | apply _root_.continuous_polynomial_two_variables <;> assumption
  | solve | symm; apply _root_.continuous_polynomial_two_variables <;> assumption

#print axioms recovered_12
alias «continuous_polynomial_two_variables» := recovered_12

lemma recovered_13 {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : X → Y) (g : X → Z) (hf : Continuous f) (hg : Continuous g) :
    Continuous (pairing f g) := by
  change Continuous (fun x => (f x, g x))
  exact Continuous.prodMk hf hg

/-  Proposition 2.9: If `X` is a topological space and `f : X → ℝ^m`,
`g : X → ℝ^n` are continuous (with the Euclidean topologies), then the map
`x ↦ (f x, g x)` into `ℝ^m × ℝ^n ≃ ℝ^{m+n}` is continuous. -/

#print axioms recovered_13
alias «helperForProposition_2_9_continuous_pairing» := recovered_13

theorem recovered_14 {X : Type*} [TopologicalSpace X] {m n : ℕ}
    (f : X → EuclideanSpace ℝ (Fin m)) (g : X → EuclideanSpace ℝ (Fin n))
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (pairing f g) := by
  exact helperForProposition_2_9_continuous_pairing f g hf hg

/-  Helper for Proposition 2.10: continuity of a monomial on `ℝ^k`. -/

#print axioms recovered_14
alias «continuous_pairing_euclidean» := recovered_14

lemma recovered_15 (k : ℕ) (multi : Fin k → ℕ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin k) =>
      Finset.prod Finset.univ (fun j => x j ^ (multi j))) := by
  refine continuous_finset_prod (s:=Finset.univ) ?_
  intro j hj
  have hcoord : Continuous (fun x : EuclideanSpace ℝ (Fin k) => x j) := by
    simpa using
      (PiLp.continuous_apply (p:=2) (β:=fun _ : Fin k => ℝ) j)
  exact hcoord.pow (multi j)

/-  Helper for Proposition 2.10: continuity of a weighted monomial term. -/

#print axioms recovered_15
alias «helperForProposition_2_10_continuous_monomial» := recovered_15

lemma recovered_16 (k : ℕ)
    (I : Finset (Fin k → ℕ)) (c : {i // i ∈ I} → ℝ) (i : {i // i ∈ I}) :
    Continuous (fun x : EuclideanSpace ℝ (Fin k) =>
      c i * Finset.prod Finset.univ (fun j => x j ^ (i.1 j))) := by
  have hprod :
      Continuous (fun x : EuclideanSpace ℝ (Fin k) =>
        Finset.prod Finset.univ (fun j => x j ^ (i.1 j))) :=
    helperForProposition_2_10_continuous_monomial k i.1
  exact continuous_const.mul hprod

/-  Proposition 2.10: Let `k ≥ 1`, let `I ⊆ ℕ^k` be finite, let `c : I → ℝ`,
and define `P : ℝ^k → ℝ` by
`P(x_1, ..., x_k) = ∑_{(i_1, ..., i_k) ∈ I} c(i_1, ..., i_k) * x_1^{i_1} * ... * x_k^{i_k}`.
Then `P` is continuous on `ℝ^k` (with the Euclidean topology). -/

#print axioms recovered_16
alias «helperForProposition_2_10_continuous_weighted_monomial» := recovered_16

theorem recovered_17 (k : ℕ) (hk : 1 ≤ k)
    (I : Finset (Fin k → ℕ)) (c : {i // i ∈ I} → ℝ) :
    let P : EuclideanSpace ℝ (Fin k) → ℝ :=
        fun x =>
          Finset.sum I.attach (fun i =>
            c i * Finset.prod Finset.univ (fun j => x j ^ (i.1 j)))
    ;
    Continuous P := by
  first
  | exact _root_.continuous_polynomial_multi_index
  | exact _root_.continuous_polynomial_multi_index (k := k) (hk := hk) (I := I) (c := c)
  | solve | apply _root_.continuous_polynomial_multi_index <;> assumption
  | solve | symm; apply _root_.continuous_polynomial_multi_index <;> assumption

#print axioms recovered_17
alias «continuous_polynomial_multi_index» := recovered_17

def recovered_18 (X Y : Type*) [MetricSpace X] [MetricSpace Y] :
    (X × Y) → (X × Y) → ℝ :=
  fun p q => dist p.1 q.1 + dist p.2 q.2

                                                                              

example : @recovered_18 = (by first | exact @_root_.prodSumDist | (apply _root_.prodSumDist <;> assumption) | (intros; apply _root_.prodSumDist <;> assumption)) := rfl
#print axioms recovered_18
abbrev prodSumDist (X Y : Type*) [MetricSpace X] [MetricSpace Y] :
    (X × Y) → (X × Y) → ℝ :=
  fun p q => dist p.1 q.1 + dist p.2 q.2

                                                                              

lemma recovered_19 (X Y : Type*)
    [MetricSpace X] [MetricSpace Y] :
    ∀ p : X × Y, prodSumDist (X:=X) (Y:=Y) p p = 0 := by
  first
  | exact _root_.prodSumDist_self
  | exact _root_.prodSumDist_self (X := X) (Y := Y)
  | solve | apply _root_.prodSumDist_self <;> assumption
  | solve | symm; apply _root_.prodSumDist_self <;> assumption

#print axioms recovered_19
alias «helperForProposition_2_11_prodSumDist_self» := recovered_19

lemma recovered_20 (X Y : Type*)
    [MetricSpace X] [MetricSpace Y] :
    ∀ p q : X × Y,
      prodSumDist (X:=X) (Y:=Y) p q = prodSumDist (X:=X) (Y:=Y) q p := by
  first
  | exact _root_.prodSumDist_comm
  | exact _root_.prodSumDist_comm (X := X) (Y := Y)
  | solve | apply _root_.prodSumDist_comm <;> assumption
  | solve | symm; apply _root_.prodSumDist_comm <;> assumption

#print axioms recovered_20
alias «helperForProposition_2_11_prodSumDist_comm» := recovered_20

lemma recovered_21 (X Y : Type*)
    [MetricSpace X] [MetricSpace Y] :
    ∀ p q r : X × Y,
      prodSumDist (X:=X) (Y:=Y) p r ≤
        prodSumDist (X:=X) (Y:=Y) p q + prodSumDist (X:=X) (Y:=Y) q r := by
  first
  | exact _root_.prodSumDist_triangle
  | exact _root_.prodSumDist_triangle (X := X) (Y := Y)
  | solve | apply _root_.prodSumDist_triangle <;> assumption
  | solve | symm; apply _root_.prodSumDist_triangle <;> assumption

#print axioms recovered_21
alias «helperForProposition_2_11_prodSumDist_triangle» := recovered_21

lemma recovered_22 (X Y : Type*)
    [MetricSpace X] [MetricSpace Y] :
    ∀ {p q : X × Y},
      prodSumDist (X:=X) (Y:=Y) p q = 0 → p = q := by
  first
  | exact _root_.eq_of_prodSumDist_eq_zero
  | exact _root_.eq_of_prodSumDist_eq_zero (X := X) (Y := Y)
  | solve | apply _root_.eq_of_prodSumDist_eq_zero <;> assumption
  | solve | symm; apply _root_.eq_of_prodSumDist_eq_zero <;> assumption

#print axioms recovered_22
alias «helperForProposition_2_11_eq_of_prodSumDist_eq_zero» := recovered_22

theorem recovered_23 (X Y : Type*) [MetricSpace X] [MetricSpace Y] :
    ∃ m : MetricSpace (X × Y), m.dist = prodSumDist (X:=X) (Y:=Y) := by
  first
  | exact _root_.metricSpace_prod_sum_dist
  | exact _root_.metricSpace_prod_sum_dist (X := X) (Y := Y)
  | solve | apply _root_.metricSpace_prod_sum_dist <;> assumption
  | solve | symm; apply _root_.metricSpace_prod_sum_dist <;> assumption

#print axioms recovered_23
alias «metricSpace_prod_sum_dist» := recovered_23

lemma recovered_24
    (f : ℝ × ℝ → ℝ) (x0 y0 : ℝ) (hf : ContinuousAt f (x0, y0)) :
    ∀ {ε : ℝ}, 0 < ε →
      ∀ᶠ x in nhds x0, ∀ᶠ y in nhds y0,
        f (x, y) ∈ Set.Ioo (f (x0, y0) - ε) (f (x0, y0) + ε) := by
  intro ε hε
  set f0 : ℝ := f (x0, y0)
  have hdist : ∀ᶠ p in nhds (x0, y0), dist (f p) f0 < ε := by
    have h := (Metric.tendsto_nhds.1 hf.tendsto) ε hε
    simpa [f0] using h
  have hIoo :
      ∀ᶠ p in nhds (x0, y0), f p ∈ Set.Ioo (f0 - ε) (f0 + ε) := by
    refine hdist.mono ?_
    intro p hp
    have habs : |f p - f0| < ε := by
      simpa [Real.dist_eq] using hp
    have hlt : -ε < f p - f0 ∧ f p - f0 < ε := (abs_lt).1 habs
    have hleft : f0 - ε < f p := by
      linarith [hlt.1]
    have hright : f p < f0 + ε := by
      linarith [hlt.2]
    exact And.intro hleft hright
  have hprod :
      ∀ᶠ p in nhds x0 ×ˢ nhds y0, f p ∈ Set.Ioo (f0 - ε) (f0 + ε) := by
    simpa [nhds_prod_eq] using hIoo
  rcases (Filter.eventually_prod_iff).1 hprod with ⟨pa, hpa, pb, hpb, h⟩
  refine hpa.mono ?_
  intro x hx
  have hpb' : ∀ᶠ y in nhds y0, pb y := hpb
  exact hpb'.mono (fun y hy => h hx hy)

/-  Helper for Proposition 2.12: outer limsup (inner `y`) tends to `f (x0,y0)`. -/

#print axioms recovered_24
alias «helperForProposition_2_12_eventually_Ioo_of_continuousAt» := recovered_24

lemma recovered_25
    (f : ℝ × ℝ → ℝ) (x0 y0 : ℝ) (hf : ContinuousAt f (x0, y0)) :
    Filter.Tendsto (fun x => Filter.limsup (fun y => f (x, y)) (nhds y0)) (nhds x0)
      (nhds (f (x0, y0))) := by
  first
  | exact _root_.ContinuousAt.tendsto_limsup_nhds_right
  | exact _root_.ContinuousAt.tendsto_limsup_nhds_right (f := f) (x0 := x0) (y0 := y0) (hf := hf)
  | solve | apply _root_.ContinuousAt.tendsto_limsup_nhds_right <;> assumption
  | solve | symm; apply _root_.ContinuousAt.tendsto_limsup_nhds_right <;> assumption

#print axioms recovered_25
alias «helperForProposition_2_12_tendsto_outer_limsup_inner_nhds» := recovered_25

lemma recovered_26
    (f : ℝ × ℝ → ℝ) (x0 y0 : ℝ) (hf : ContinuousAt f (x0, y0)) :
    Filter.Tendsto (fun x => Filter.liminf (fun y => f (x, y)) (nhds y0)) (nhds x0)
      (nhds (f (x0, y0))) := by
  first
  | exact _root_.ContinuousAt.tendsto_liminf_nhds_right
  | exact _root_.ContinuousAt.tendsto_liminf_nhds_right (f := f) (x0 := x0) (y0 := y0) (hf := hf)
  | solve | apply _root_.ContinuousAt.tendsto_liminf_nhds_right <;> assumption
  | solve | symm; apply _root_.ContinuousAt.tendsto_liminf_nhds_right <;> assumption

#print axioms recovered_26
alias «helperForProposition_2_12_tendsto_outer_liminf_inner_nhds» := recovered_26

lemma recovered_27
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y]
    {x0 : X} {g : X → Y} {a : Y} (h : Filter.Tendsto g (nhds x0) (nhds a)) :
    g x0 = a := by
  first
  | exact _root_.eq_of_tendsto_nhds
  | exact _root_.eq_of_tendsto_nhds (X := X) (Y := Y) (x0 := x0) (g := g) (a := a) (h := h)
  | solve | apply _root_.eq_of_tendsto_nhds <;> assumption
  | solve | symm; apply _root_.eq_of_tendsto_nhds <;> assumption

#print axioms recovered_27
alias «helperForProposition_2_12_tendsto_nhds_forces_value_at_point» := recovered_27

lemma recovered_28
    (f : ℝ × ℝ → ℝ) (x0 y0 : ℝ) (hf : ContinuousAt f (x0, y0)) :
    limUnder (nhds y0) (fun y => f (x0, y)) = f (x0, y0) ∧
      limUnder (nhds x0) (fun x => f (x, y0)) = f (x0, y0) := by
  constructor
  ·
    have hpair : ContinuousAt (fun y : ℝ => (x0, y)) y0 :=
      ContinuousAt.prodMk continuousAt_const continuousAt_id
    have hy : ContinuousAt (fun y : ℝ => f (x0, y)) y0 := by
      simpa [Function.comp] using
        (ContinuousAt.comp (g:=f) (f:=fun y : ℝ => (x0, y)) hf hpair)
    have hlim :
        limUnder (nhds y0) (fun y => f (x0, y)) = f (x0, y0) :=
      Filter.Tendsto.limUnder_eq hy.tendsto
    exact hlim
  ·
    have hpair : ContinuousAt (fun x : ℝ => (x, y0)) x0 :=
      ContinuousAt.prodMk continuousAt_id continuousAt_const
    have hx : ContinuousAt (fun x : ℝ => f (x, y0)) x0 := by
      simpa [Function.comp] using
        (ContinuousAt.comp (g:=f) (f:=fun x : ℝ => (x, y0)) hf hpair)
    have hlim :
        limUnder (nhds x0) (fun x => f (x, y0)) = f (x0, y0) :=
      Filter.Tendsto.limUnder_eq hx.tendsto
    exact hlim
#print axioms recovered_28
alias «helperForProposition_2_12_limUnder_section_at_point_eq» := recovered_28

theorem recovered_29
    (f : ℝ × ℝ → ℝ) (x0 y0 : ℝ) (hf : ContinuousAt f (x0, y0)) :
    (Filter.Tendsto (fun x => Filter.limsup (fun y => f (x, y)) (nhds y0)) (nhds x0)
        (nhds (f (x0, y0))) ∧
      Filter.Tendsto (fun y => Filter.limsup (fun x => f (x, y)) (nhds x0)) (nhds y0)
        (nhds (f (x0, y0)))) ∧
    (Filter.Tendsto (fun x => Filter.liminf (fun y => f (x, y)) (nhds y0)) (nhds x0)
        (nhds (f (x0, y0))) ∧
      Filter.Tendsto (fun y => Filter.liminf (fun x => f (x, y)) (nhds x0)) (nhds y0)
        (nhds (f (x0, y0)))) ∧
    (∀ {L1 L2 : ℝ},
        Filter.Tendsto (fun x => limUnder (nhds y0) (fun y => f (x, y))) (nhds x0) (nhds L1) →
        Filter.Tendsto (fun y => limUnder (nhds x0) (fun x => f (x, y))) (nhds y0) (nhds L2) →
        L1 = L2) := by
  first
  | exact _root_.iterated_limsup_liminf_eq_of_continuousAt
  | exact _root_.iterated_limsup_liminf_eq_of_continuousAt (f := f) (x0 := x0) (y0 := y0) (hf := hf)
  | solve | apply _root_.iterated_limsup_liminf_eq_of_continuousAt <;> assumption
  | solve | symm; apply _root_.iterated_limsup_liminf_eq_of_continuousAt <;> assumption

#print axioms recovered_29
alias «iterated_limsup_liminf_eq_of_continuousAt» := recovered_29

theorem recovered_30 (f : ℝ × ℝ → ℝ)
    (hf : Continuous f) :
    (∀ x : ℝ, Continuous (fun y : ℝ => f (x, y))) ∧
      (∀ y : ℝ, Continuous (fun x : ℝ => f (x, y))) := by
  first
  | exact _root_.continuous_in_each_variable_of_continuous
  | exact _root_.continuous_in_each_variable_of_continuous (f := f) (hf := hf)
  | solve | apply _root_.continuous_in_each_variable_of_continuous <;> assumption
  | solve | symm; apply _root_.continuous_in_each_variable_of_continuous <;> assumption

#print axioms recovered_30
alias «continuous_in_each_variable_of_continuous» := recovered_30

noncomputable def recovered_31 : ℝ × ℝ → ℝ :=
  fun p =>
    if p = (0, 0) then 0 else (p.1 * p.2) / (p.1 ^ 2 + p.2 ^ 2)

                                                                             

example : @recovered_31 = (by first | exact @_root_.separateContinuityExample | (apply _root_.separateContinuityExample <;> assumption) | (intros; apply _root_.separateContinuityExample <;> assumption)) := rfl
#print axioms recovered_31
noncomputable abbrev separateContinuityExample : ℝ × ℝ → ℝ :=
  fun p =>
    if p = (0, 0) then 0 else (p.1 * p.2) / (p.1 ^ 2 + p.2 ^ 2)

                                                                             

lemma recovered_32 {x : ℝ} (hx : x ≠ 0) :
    ∀ y : ℝ, x ^ 2 + y ^ 2 ≠ 0 := by
  intro y
  have hxpos : 0 < x ^ 2 := by
    exact sq_pos_of_ne_zero hx
  have hypos : 0 ≤ y ^ 2 := by
    exact sq_nonneg y
  have hsum : 0 < x ^ 2 + y ^ 2 := by
    exact add_pos_of_pos_of_nonneg hxpos hypos
  exact ne_of_gt hsum

/-  Helper for Proposition 2.14: nonvanishing of `x^2 + y^2` when `y ≠ 0`. -/

#print axioms recovered_32
alias «helperForProposition_2_14_denominator_ne_zero_of_left_ne_zero» := recovered_32

lemma recovered_33 {y : ℝ} (hy : y ≠ 0) :
    ∀ x : ℝ, x ^ 2 + y ^ 2 ≠ 0 := by
  intro x
  have hypos : 0 < y ^ 2 := by
    exact sq_pos_of_ne_zero hy
  have hxpos : 0 ≤ x ^ 2 := by
    exact sq_nonneg x
  have hsum : 0 < x ^ 2 + y ^ 2 := by
    exact add_pos_of_nonneg_of_pos hxpos hypos
  exact ne_of_gt hsum

/-  Helper for Proposition 2.14: continuity of the rational expression with fixed nonzero `x`. -/

#print axioms recovered_33
alias «helperForProposition_2_14_denominator_ne_zero_of_right_ne_zero» := recovered_33

lemma recovered_34 {x : ℝ} (hx : x ≠ 0) :
    Continuous (fun y : ℝ => (x * y) / (x ^ 2 + y ^ 2)) := by
  have hnum : Continuous (fun y : ℝ => x * y) := by
    simpa using (continuous_const.mul continuous_id)
  have hpow : Continuous (fun y : ℝ => y ^ 2) := by
    simpa using (continuous_pow 2)
  have hden : Continuous (fun y : ℝ => x ^ 2 + y ^ 2) := by
    simpa using (continuous_const.add hpow)
  have hdenom : ∀ y : ℝ, x ^ 2 + y ^ 2 ≠ 0 :=
    helperForProposition_2_14_denominator_ne_zero_of_left_ne_zero (x:=x) hx
  exact Continuous.div hnum hden hdenom

/-  Helper for Proposition 2.14: continuity of the rational expression with fixed nonzero `y`. -/

#print axioms recovered_34
alias «helperForProposition_2_14_continuous_rational_fix_left» := recovered_34

lemma recovered_35 {y : ℝ} (hy : y ≠ 0) :
    Continuous (fun x : ℝ => (x * y) / (x ^ 2 + y ^ 2)) := by
  have hnum : Continuous (fun x : ℝ => x * y) := by
    simpa using (continuous_id.mul continuous_const)
  have hpow : Continuous (fun x : ℝ => x ^ 2) := by
    simpa using (continuous_pow 2)
  have hden : Continuous (fun x : ℝ => x ^ 2 + y ^ 2) := by
    simpa using (hpow.add continuous_const)
  have hdenom : ∀ x : ℝ, x ^ 2 + y ^ 2 ≠ 0 :=
    helperForProposition_2_14_denominator_ne_zero_of_right_ne_zero (y:=y) hy
  exact Continuous.div hnum hden hdenom

/-  Helper for Proposition 2.14: simplify the `y`-section when `x ≠ 0`. -/

#print axioms recovered_35
alias «helperForProposition_2_14_continuous_rational_fix_right» := recovered_35

lemma recovered_36 {x : ℝ} (hx : x ≠ 0) :
    (fun y : ℝ => separateContinuityExample (x, y)) =
      (fun y : ℝ => (x * y) / (x ^ 2 + y ^ 2)) := by
  funext y
  have hxy : (x, y) ≠ (0, 0) := by
    intro hxy
    have hx0 : x = 0 := by
      have h := congrArg Prod.fst hxy
      simpa using h
    exact hx hx0
  simp [separateContinuityExample, hxy]
#print axioms recovered_36
alias «helperForProposition_2_14_simp_section_of_left_ne_zero» := recovered_36

lemma recovered_37 {y : ℝ} (hy : y ≠ 0) :
    (fun x : ℝ => separateContinuityExample (x, y)) =
      (fun x : ℝ => (x * y) / (x ^ 2 + y ^ 2)) := by
  funext x
  have hxy : (x, y) ≠ (0, 0) := by
    intro hxy
    have hy0 : y = 0 := by
      have h := congrArg Prod.snd hxy
      simpa using h
    exact hy hy0
  simp [separateContinuityExample, hxy]
#print axioms recovered_37
alias «helperForProposition_2_14_simp_section_of_right_ne_zero» := recovered_37

lemma recovered_38 :
    (fun y : ℝ => separateContinuityExample (0, y)) = (fun _ => (0 : ℝ)) := by
  first
  | exact _root_.separateContinuityExample_section_left_zero
  | solve | apply _root_.separateContinuityExample_section_left_zero <;> assumption
  | solve | symm; apply _root_.separateContinuityExample_section_left_zero <;> assumption

#print axioms recovered_38
alias «helperForProposition_2_14_section_left_zero» := recovered_38

lemma recovered_39 :
    (fun x : ℝ => separateContinuityExample (x, 0)) = (fun _ => (0 : ℝ)) := by
  first
  | exact _root_.separateContinuityExample_section_right_zero
  | solve | apply _root_.separateContinuityExample_section_right_zero <;> assumption
  | solve | symm; apply _root_.separateContinuityExample_section_right_zero <;> assumption

#print axioms recovered_39
alias «helperForProposition_2_14_section_right_zero» := recovered_39

theorem recovered_40 :
    (∀ x : ℝ, Continuous (fun y : ℝ => separateContinuityExample (x, y))) ∧
      (∀ y : ℝ, Continuous (fun x : ℝ => separateContinuityExample (x, y))) := by
  first
  | exact _root_.continuous_in_each_variable_separateContinuityExample
  | solve | apply _root_.continuous_in_each_variable_separateContinuityExample <;> assumption
  | solve | symm; apply _root_.continuous_in_each_variable_separateContinuityExample <;> assumption

#print axioms recovered_40
alias «continuous_in_each_variable_separateContinuityExample» := recovered_40
end Section02
end Chap02



end Recovery_F_868bafb0bbb9bb0e4bd0e84d
