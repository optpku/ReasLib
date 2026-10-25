import experiment.«optlib-merge».tests.ImageLiminfRecovery
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Algebra.Order.Group.Pointwise.Bounds
noncomputable section
open Set Filter Topology
namespace OptlibRecovery.ImageLiminf
section
variable {A B : real_liminf}

lemma α_inequ'' (k : ℕ) : ∀n ≥ k, B.x n ≥ B.α k := by
  intro n hn
  exact csInf_le (A_BddBelow k) (sub_self B.x k n hn)

lemma α_inequ' (inequ : ∀n, A.x n ≥ B.x n) (k : ℕ) : ∀n ≥ k, A.x n ≥ B.α k := by
  intro n hn
  exact csInf_le_of_le (A_BddBelow k) (sub_self B.x k n hn) (inequ n)

lemma α_inequ (inequ : ∀n, A.x n ≥ B.x n) : ∀n, A.α n ≥ B.α n := by
  intro k
  have hr (f : ℕ → ℝ) : {y | ∃n ≥ k, f n = y} = range (fun n : Ici k => f n) := by
    ext y
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact ⟨⟨n, hn⟩, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨n, n.property, rfl⟩
  change sInf {y | ∃n ≥ k, B.x n = y} ≤ sInf {y | ∃n ≥ k, A.x n = y}
  rw [hr B.x, hr A.x]
  apply ciInf_mono
  · apply B.hx.mono
    rintro y ⟨n, rfl⟩
    exact ⟨(n : ℕ), rfl⟩
  · intro n
    exact inequ n

-- hxα controls eventual lower bounds, even when A.x has no global upper bound.
private lemma source_isCoboundedUnder_ge (A : real_liminf) :
    atTop.IsCoboundedUnder (· ≥ ·) A.x := by
  refine ⟨lim_inf A, ?_⟩
  intro b hb
  have hbt : ∀ᶠn : ℕ in atTop, b ≤ A.x n := hb
  obtain ⟨k, hk⟩ := eventually_atTop.mp hbt
  have hbi : b ≤ A.α k := by
    apply le_csInf (A_nonempty k)
    rintro y ⟨n, hn, rfl⟩
    exact hk n hn
  exact hbi.trans (liminf_ge A k)

variable (A B) in
lemma ge_of_liminf (inequ : ∀n, A.x n ≥ B.x n) : lim_inf A ≥ lim_inf B := by
  rw [lim_inf_eq_filter_liminf A, lim_inf_eq_filter_liminf B]
  exact Filter.liminf_le_liminf (Eventually.of_forall inequ)
    B.hx.isBoundedUnder_of_range (source_isCoboundedUnder_ge A)

lemma add_BddBelow : BddBelow (range (A.x+B.x)) := BddBelow.range_add A.hx B.hx

lemma add_BddAbove' (hAa : BddAbove (range A.x)) (hBa : BddAbove (range B.x)) :
    BddAbove (range (A.x+B.x)) := BddAbove.range_add hAa hBa

variable (A B) in
def add_real_liminf (hAa : BddAbove (range A.x)) (hBa : BddAbove (range B.x)) : real_liminf :=
  bounded_liminf add_BddBelow (add_BddAbove' hAa hBa)

lemma add_eq_add (hAa : BddAbove (range A.x)) (hBa : BddAbove (range B.x)) :
    (add_real_liminf A B hAa hBa).x = A.x+B.x := rfl

lemma sinf_le_mem (k : ℕ) : ∀n ≥ k, sInf {x | ∃n, k ≤ n ∧ A.x n = x} ≤ A.x n := by
  intro n hn
  exact csInf_le (A_BddBelow k) (sub_self A.x k n hn)

lemma add_le_sinf (hAa : BddAbove (range A.x)) (hBa : BddAbove (range B.x)) :
    ∀k, sInf {x | ∃n, k ≤ n ∧ A.x n = x} + sInf {x | ∃n, k ≤ n ∧ B.x n = x} ≤
      sInf {x | ∃n, k ≤ n ∧ (add_real_liminf A B hAa hBa).x n = x} := by
  intro k
  apply le_csInf (A_nonempty (A := add_real_liminf A B hAa hBa) k)
  rintro y ⟨n, hn, rfl⟩
  change A.α k+B.α k ≤ A.x n+B.x n
  exact add_le_add (sinf_le_mem k n hn) (sinf_le_mem k n hn)

lemma inf_ge_add (hAa : BddAbove (range A.x)) (hBa : BddAbove (range B.x)) :
    ∀k, (add_real_liminf A B hAa hBa).α k ≥ A.α k+B.α k :=
  add_le_sinf hAa hBa

lemma tendsto_add : Tendsto (A.α+B.α) atTop (𝓝 (lim_inf A+lim_inf B)) :=
  (lim_inf_def A).add (lim_inf_def B)

lemma add_liminf_ge_liminf_add (hAa : BddAbove (range A.x)) (hBa : BddAbove (range B.x)) :
    lim_inf (add_real_liminf A B hAa hBa) ≥ lim_inf A+lim_inf B := by
  rw [lim_inf_eq_filter_liminf, lim_inf_eq_filter_liminf, lim_inf_eq_filter_liminf]
  change Filter.liminf A.x atTop + Filter.liminf B.x atTop ≤ Filter.liminf (A.x+B.x) atTop
  exact le_liminf_add A.hx.isBoundedUnder_of_range hAa.isBoundedUnder_of_range
    B.hx.isBoundedUnder_of_range hBa.isBoundedUnder_of_range.isCoboundedUnder_ge
end
end OptlibRecovery.ImageLiminf
