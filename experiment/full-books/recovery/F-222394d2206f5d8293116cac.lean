import Lean
import Mathlib
import Analysis2_Tao_2022.Chap03.section03
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_222394d2206f5d8293116cac



open scoped Topology
open Filter

section Chap03
section Section03

/-  Theorem 3.3.1: [Uniform limits preserve continuity I] Suppose `(X, d_X)` and `(Y, d_Y)` are
metric spaces, `f^{(n)} : X → Y` converges uniformly to `f : X → Y`, and `x0 ∈ X`. If each
`f^{(n)}` is continuous at `x0`, then `f` is continuous at `x0`. -/

theorem recovered_0
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {fseq : ℕ → X → Y} {f : X → Y} (h_unif : TendstoUniformly fseq f atTop)
    (x0 : X) (hcont : ∀ n, ContinuousAt (fseq n) x0) :
    ContinuousAt f x0 := by
  first
  | exact _root_.uniformLimit_continuousAt
  | solve | apply _root_.uniformLimit_continuousAt <;> assumption

#print axioms recovered_0

theorem recovered_1
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {fseq : ℕ → X → Y} {f : X → Y} (h_unif : TendstoUniformly fseq f atTop)
    (hcont : ∀ n, Continuous (fseq n)) :
    Continuous f := by
  first
  | exact _root_.uniformLimit_continuous
  | solve | apply _root_.uniformLimit_continuous <;> assumption

#print axioms recovered_1

lemma recovered_2
    {X : Type*} [TopologicalSpace X] {E : Set X} {x0 : X}
    (hx0 : x0 ∈ closure E) :
    (Filter.comap (fun x : E => (x : X)) (𝓝 x0)).NeBot := by
  first
  | exact _root_.helperForProp_3_3_3_comap_neBot
  | solve | apply _root_.helperForProp_3_3_3_comap_neBot <;> assumption

#print axioms recovered_2

lemma recovered_3
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {F : Filter X} {g : X → Y} {l : Y} (hlim : Tendsto g F (𝓝 l)) :
    ∀ ε > 0, {x : X | dist (g x) l < ε} ∈ F := by
  first
  | exact _root_.helperForProp_3_3_3_eventually_dist_lt_of_hlim
  | solve | apply _root_.helperForProp_3_3_3_eventually_dist_lt_of_hlim <;> assumption

#print axioms recovered_3

lemma recovered_4
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {E : Set X} {fseq : ℕ → E → Y} {f : E → Y} (h_unif : TendstoUniformly fseq f atTop)
    (x0 : X) (hx0 : x0 ∈ closure E) (ℓ : ℕ → Y)
    (hlim :
      ∀ n, Tendsto (fseq n)
        (Filter.comap (fun x : E => (x : X)) (𝓝 x0)) (𝓝 (ℓ n))) :
    CauchySeq ℓ := by
  exact _root_.helperForProp_3_3_3_cauchySeq_ell (X := X) (Y := Y) h_unif x0 hx0 ℓ hlim

#print axioms recovered_4

lemma recovered_5
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {E : Set X} {fseq : ℕ → E → Y} {f : E → Y} (h_unif : TendstoUniformly fseq f atTop)
    (x0 : X) (ℓ : ℕ → Y)
    (hlim :
      ∀ n, Tendsto (fseq n)
        (Filter.comap (fun x : E => (x : X)) (𝓝 x0)) (𝓝 (ℓ n)))
    {l : Y} (hl : Tendsto ℓ atTop (𝓝 l)) :
    Tendsto f (Filter.comap (fun x : E => (x : X)) (𝓝 x0)) (𝓝 l) := by
  first
  | exact _root_.helperForProp_3_3_3_tendsto_f_limit
  | solve | apply _root_.helperForProp_3_3_3_tendsto_f_limit <;> assumption

#print axioms recovered_5

theorem recovered_6
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompleteSpace Y]
    {E : Set X} {fseq : ℕ → E → Y} {f : E → Y} (h_unif : TendstoUniformly fseq f atTop)
    (x0 : X) (hx0 : x0 ∈ closure E) (ℓ : ℕ → Y)
    (hlim :
      ∀ n, Tendsto (fseq n)
        (Filter.comap (fun x : E => (x : X)) (𝓝 x0)) (𝓝 (ℓ n))) :
    ∃ l : Y, Tendsto ℓ atTop (𝓝 l) ∧
      Tendsto f (Filter.comap (fun x : E => (x : X)) (𝓝 x0)) (𝓝 l) := by
  first
  | exact _root_.uniformLimit_interchange_limits
  | solve | apply _root_.uniformLimit_interchange_limits <;> assumption

#print axioms recovered_6

lemma recovered_7
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {fseq : ℕ → X → Y} {f : X → Y} (h_unif : TendstoUniformly fseq f atTop) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x : X, dist (fseq n x) (f x) < ε := by
  first
  | exact _root_.helperForProp_3_3_4_unif_dist_lt
  | solve | apply _root_.helperForProp_3_3_4_unif_dist_lt <;> assumption

#print axioms recovered_7

lemma recovered_8
    {Y : Type*} [MetricSpace Y] (a b c d e : Y) :
    dist a e ≤ dist a b + dist b c + dist c d + dist d e := by
  first
  | exact _root_.helperForProp_3_3_4_dist_triangle5
  | solve | apply _root_.helperForProp_3_3_4_dist_triangle5 <;> assumption

#print axioms recovered_8

theorem recovered_9
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {fseq : ℕ → X → Y} {f : X → Y} (h_unif : TendstoUniformly fseq f atTop)
    (hcont : ∀ n, Continuous (fseq n))
    {xseq : ℕ → X} {x : X} (hx : Tendsto xseq atTop (𝓝 x)) :
    Tendsto (fun n => fseq n (xseq n)) atTop (𝓝 (f x)) := by
  first
  | exact _root_.uniformLimit_eval_tendsto
  | solve | apply _root_.uniformLimit_eval_tendsto <;> assumption

#print axioms recovered_9

def recovered_10
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) : Prop :=
  ∃ y0 : Y, ∃ R : ℝ, 0 < R ∧ ∀ x : X, dist (f x) y0 < R

/-  Helper for Proposition 3.3.5: boundedness is stable under a uniform perturbation. -/

example : @recovered_10 = @_root_.IsBoundedFunction := rfl
#print axioms recovered_10

lemma recovered_11
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f g : X → Y} {ε : ℝ} (hε : 0 < ε)
    (hbounded : IsBoundedFunction g) (hfg : ∀ x, dist (f x) (g x) < ε) :
    IsBoundedFunction f := by
  first
  | exact _root_.helperForProp_3_3_5_isBounded_of_uniform_dist_lt
  | solve | apply _root_.helperForProp_3_3_5_isBounded_of_uniform_dist_lt <;> assumption

#print axioms recovered_11

theorem recovered_12
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {fseq : ℕ → X → Y} {f : X → Y} (h_unif : TendstoUniformly fseq f atTop)
    (hbounded : ∀ n, IsBoundedFunction (fseq n)) :
    IsBoundedFunction f := by
  first
  | exact _root_.uniformLimit_bounded
  | solve | apply _root_.uniformLimit_bounded <;> assumption

#print axioms recovered_12

theorem recovered_13
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {fseq : ℕ → X → Y} {f : X → Y} (h_unif : TendstoUniformly fseq f atTop)
    (hbounded : ∀ n, IsBoundedFunction (fseq n)) :
    IsBoundedFunction f := by
  first
  | exact _root_.uniformLimit_boundedness
  | solve | apply _root_.uniformLimit_boundedness <;> assumption

#print axioms recovered_13
end Section03
end Chap03



end Recovery_F_222394d2206f5d8293116cac
