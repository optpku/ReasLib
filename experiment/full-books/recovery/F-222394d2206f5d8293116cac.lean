import Lean
import Mathlib
import Analysis2_Tao_2022.Chap03.section03
import ReasLib.Topology.BoundedFunction
import ReasLib.Topology.UniformSpace.UniformConvergence
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_222394d2206f5d8293116cac



open scoped Topology
open Filter

section Chap03
section Section03

                                                                                               
                                                                                          
                                                                   

theorem recovered_0
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {fseq : ℕ → X → Y} {f : X → Y} (h_unif : TendstoUniformly fseq f atTop)
    (x0 : X) (hcont : ∀ n, ContinuousAt (fseq n) x0) :
    ContinuousAt f x0 := by
  first
  | exact _root_.uniformLimit_continuousAt
  | exact _root_.uniformLimit_continuousAt (X := X) (Y := Y) (fseq := fseq) (f := f) (h_unif := h_unif) (x0 := x0) (hcont := hcont)
  | solve | apply _root_.uniformLimit_continuousAt <;> assumption
  | solve | symm; apply _root_.uniformLimit_continuousAt <;> assumption

#print axioms recovered_0
alias «uniformLimit_continuousAt» := recovered_0

theorem recovered_1
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {fseq : ℕ → X → Y} {f : X → Y} (h_unif : TendstoUniformly fseq f atTop)
    (hcont : ∀ n, Continuous (fseq n)) :
    Continuous f := by
  first
  | exact _root_.uniformLimit_continuous
  | exact _root_.uniformLimit_continuous (X := X) (Y := Y) (fseq := fseq) (f := f) (h_unif := h_unif) (hcont := hcont)
  | solve | apply _root_.uniformLimit_continuous <;> assumption
  | solve | symm; apply _root_.uniformLimit_continuous <;> assumption

#print axioms recovered_1
alias «uniformLimit_continuous» := recovered_1

lemma recovered_2
    {X : Type*} [TopologicalSpace X] {E : Set X} {x0 : X}
    (hx0 : x0 ∈ closure E) :
    (Filter.comap (fun x : E => (x : X)) (𝓝 x0)).NeBot := by
  simpa using (mem_closure_iff_comap_neBot (s := E) (x := x0)).1 hx0

#print axioms recovered_2
alias «helperForProp_3_3_3_comap_neBot» := recovered_2

lemma recovered_3
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {F : Filter X} {g : X → Y} {l : Y} (hlim : Tendsto g F (𝓝 l)) :
    ∀ ε > 0, {x : X | dist (g x) l < ε} ∈ F := by
  intro ε hε
  have hball : Metric.ball l ε ∈ 𝓝 l := Metric.ball_mem_nhds _ hε
  have hmem : ∀ᶠ x in F, g x ∈ Metric.ball l ε := hlim.eventually_mem hball
  have hmem' : {x : X | g x ∈ Metric.ball l ε} ∈ F := hmem
  simpa [Metric.mem_ball] using hmem'

#print axioms recovered_3
alias «helperForProp_3_3_3_eventually_dist_lt_of_hlim» := recovered_3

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
alias «helperForProp_3_3_3_cauchySeq_ell» := recovered_4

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
  | exact _root_.helperForProp_3_3_3_tendsto_f_limit (X := X) (Y := Y) (E := E) (fseq := fseq) (f := f) (h_unif := h_unif) (x0 := x0) (ℓ := ℓ) (hlim := hlim) (l := l) (hl := hl)
  | solve | apply _root_.helperForProp_3_3_3_tendsto_f_limit <;> assumption
  | solve | symm; apply _root_.helperForProp_3_3_3_tendsto_f_limit <;> assumption

#print axioms recovered_5
alias «helperForProp_3_3_3_tendsto_f_limit» := recovered_5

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
  | exact _root_.uniformLimit_interchange_limits (X := X) (Y := Y) (E := E) (fseq := fseq) (f := f) (h_unif := h_unif) (x0 := x0) (hx0 := hx0) (ℓ := ℓ) (hlim := hlim)
  | solve | apply _root_.uniformLimit_interchange_limits <;> assumption
  | solve | symm; apply _root_.uniformLimit_interchange_limits <;> assumption

#print axioms recovered_6
alias «uniformLimit_interchange_limits» := recovered_6

lemma recovered_7
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {fseq : ℕ → X → Y} {f : X → Y} (h_unif : TendstoUniformly fseq f atTop) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x : X, dist (fseq n x) (f x) < ε := by
  intro ε hε
  have h_unif' :
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ x : X, dist (f x) (fseq n x) < ε :=
    (Metric.tendstoUniformly_iff (F := fseq) (f := f) (p := atTop)).1 h_unif
  have h_eventually := h_unif' ε hε
  refine h_eventually.mono ?_
  intro n hn x
  simpa [dist_comm] using hn x

#print axioms recovered_7
alias «helperForProp_3_3_4_unif_dist_lt» := recovered_7

lemma recovered_8
    {Y : Type*} [MetricSpace Y] (a b c d e : Y) :
    dist a e ≤ dist a b + dist b c + dist c d + dist d e := by
  have h1 : dist a e ≤ dist a b + dist b c + dist c e := dist_triangle4 a b c e
  have h2 : dist c e ≤ dist c d + dist d e := dist_triangle c d e
  have h3 :
      dist a b + dist b c + dist c e ≤ dist a b + dist b c + dist c d + dist d e := by
    linarith
  exact le_trans h1 h3

#print axioms recovered_8
alias «helperForProp_3_3_4_dist_triangle5» := recovered_8

theorem recovered_9
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {fseq : ℕ → X → Y} {f : X → Y} (h_unif : TendstoUniformly fseq f atTop)
    (hcont : ∀ n, Continuous (fseq n))
    {xseq : ℕ → X} {x : X} (hx : Tendsto xseq atTop (𝓝 x)) :
    Tendsto (fun n => fseq n (xseq n)) atTop (𝓝 (f x)) := by
  first
  | exact _root_.uniformLimit_eval_tendsto
  | exact _root_.uniformLimit_eval_tendsto (X := X) (Y := Y) (fseq := fseq) (f := f) (h_unif := h_unif) (hcont := hcont) (xseq := xseq) (x := x) (hx := hx)
  | solve | apply _root_.uniformLimit_eval_tendsto <;> assumption
  | solve | symm; apply _root_.uniformLimit_eval_tendsto <;> assumption

#print axioms recovered_9
alias «uniformLimit_eval_tendsto» := recovered_9

def recovered_10
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) : Prop :=
  ∃ y0 : Y, ∃ R : ℝ, 0 < R ∧ ∀ x : X, dist (f x) y0 < R

                                                                                        

example : @recovered_10 = (by first | exact @_root_.IsBoundedFunction | (apply _root_.IsBoundedFunction <;> assumption) | (intros; apply _root_.IsBoundedFunction <;> assumption)) := rfl
#print axioms recovered_10
abbrev IsBoundedFunction
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) : Prop :=
  ∃ y0 : Y, ∃ R : ℝ, 0 < R ∧ ∀ x : X, dist (f x) y0 < R

                                                                                        

lemma recovered_11
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f g : X → Y} {ε : ℝ} (hε : 0 < ε)
    (hbounded : IsBoundedFunction g) (hfg : ∀ x, dist (f x) (g x) < ε) :
    IsBoundedFunction f := by
  first
  | exact _root_.helperForProp_3_3_5_isBounded_of_uniform_dist_lt
  | exact _root_.helperForProp_3_3_5_isBounded_of_uniform_dist_lt (X := X) (Y := Y) (f := f) (g := g) (ε := ε) (hε := hε) (hbounded := hbounded) (hfg := hfg)
  | solve | apply _root_.helperForProp_3_3_5_isBounded_of_uniform_dist_lt <;> assumption
  | solve | symm; apply _root_.helperForProp_3_3_5_isBounded_of_uniform_dist_lt <;> assumption

#print axioms recovered_11
alias «helperForProp_3_3_5_isBounded_of_uniform_dist_lt» := recovered_11

theorem recovered_12
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {fseq : ℕ → X → Y} {f : X → Y} (h_unif : TendstoUniformly fseq f atTop)
    (hbounded : ∀ n, IsBoundedFunction (fseq n)) :
    IsBoundedFunction f := by
  first
  | exact _root_.uniformLimit_bounded
  | exact _root_.uniformLimit_bounded (X := X) (Y := Y) (fseq := fseq) (f := f) (h_unif := h_unif) (hbounded := hbounded)
  | solve | apply _root_.uniformLimit_bounded <;> assumption
  | solve | symm; apply _root_.uniformLimit_bounded <;> assumption

#print axioms recovered_12
alias «uniformLimit_bounded» := recovered_12

theorem recovered_13
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {fseq : ℕ → X → Y} {f : X → Y} (h_unif : TendstoUniformly fseq f atTop)
    (hbounded : ∀ n, IsBoundedFunction (fseq n)) :
    IsBoundedFunction f := uniformLimit_bounded (h_unif := h_unif) hbounded

#print axioms recovered_13
alias «uniformLimit_boundedness» := recovered_13
end Section03
end Chap03



end Recovery_F_222394d2206f5d8293116cac
