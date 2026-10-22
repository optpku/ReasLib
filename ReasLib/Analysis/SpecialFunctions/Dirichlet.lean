module

public import Mathlib.Topology.Instances.Irrational
public import Mathlib.Topology.Sequences
public import Mathlib.Tactic.NormNum

public section

open Filter
open scoped Topology Rat

namespace Real

/-- The Dirichlet function is 1 at rational real numbers and 0 at irrational real numbers. -/
noncomputable def dirichlet (x : ℝ) : ℝ :=
  by
    classical
    exact if h : ∃ q : ℚ, (q : ℝ) = x then 1 else 0

/-- The Dirichlet function has value 1 at every real number represented by a rational. -/
lemma dirichlet_value_rational {x : ℝ}
    (hx : ∃ q : ℚ, (q : ℝ) = x) : dirichlet x = 1 := by
  classical
  simp [dirichlet, hx]

/-- The Dirichlet function has value 0 at every real number not represented by a rational. -/
lemma dirichlet_value_irrational {x : ℝ}
    (hx : ¬ ∃ q : ℚ, (q : ℝ) = x) : dirichlet x = 0 := by
  classical
  simp [dirichlet, hx]

/-- The Dirichlet function is discontinuous at every real number. -/
lemma not_continuousAt_dirichlet (c : ℝ) : ¬ ContinuousAt dirichlet c := by
  classical
  intro hc
  by_cases hrat : ∃ q : ℚ, (q : ℝ) = c
  · obtain ⟨u, hu_irr, hu_tend⟩ :=
      mem_closure_iff_seq_limit.1 (dense_irrational c)
    have hconst : ∀ n, dirichlet (u n) = (0 : ℝ) := by
      intro n
      have hnot : ¬ ∃ q : ℚ, (q : ℝ) = u n := by
        simpa [Irrational] using hu_irr n
      simpa using dirichlet_value_irrational (x := u n) hnot
    have hcomp := hc.tendsto.comp hu_tend
    have hlim_zero :
        Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (dirichlet c)) := by
      convert hcomp using 1
      · funext n
        simp [Function.comp, hconst]
    have hrat_val : dirichlet c = 1 := dirichlet_value_rational hrat
    have hzero :
        (0 : ℝ) = dirichlet c :=
      tendsto_nhds_unique (f := fun _ : ℕ => (0 : ℝ)) tendsto_const_nhds hlim_zero
    have : (0 : ℝ) = (1 : ℝ) := hzero.trans hrat_val
    exact (by norm_num : (0 : ℝ) ≠ 1) this
  · have hdc : dirichlet c = 0 := dirichlet_value_irrational hrat
    obtain ⟨q, _, _, hv_tend⟩ := exists_seq_rat_strictMono_tendsto c
    let v : ℕ → ℝ := fun n => (q n : ℝ)
    have hv_rat (n : ℕ) : ∃ r : ℚ, (r : ℝ) = v n := ⟨q n, rfl⟩
    have hconst : ∀ n, dirichlet (v n) = (1 : ℝ) := by
      intro n
      obtain ⟨q, hq⟩ := hv_rat n
      simpa [hq] using dirichlet_value_rational (x := v n) ⟨q, hq⟩
    have hcomp : Tendsto (fun n => dirichlet (v n)) atTop (𝓝 (dirichlet c)) :=
      hc.tendsto.comp hv_tend
    have hlim_one :
        Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 (dirichlet c)) := by
      convert hcomp using 1
      · funext n
        simp [hconst]
    have hone :
        (1 : ℝ) = dirichlet c :=
      tendsto_nhds_unique (f := fun _ : ℕ => (1 : ℝ)) tendsto_const_nhds hlim_one
    have : (1 : ℝ) = (0 : ℝ) := hone.trans hdc
    exact (by norm_num : (1 : ℝ) ≠ 0) this

end Real
