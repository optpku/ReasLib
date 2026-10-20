import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_9
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_10
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_8
import ReasLib.Analysis.Calculus.DirectionalDerivative
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_7c55427383e92aaf18123028

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name





                                                                               

universe u v

open Filter
open scoped Topology

section

variable {E : Type u} {ι : Type v}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [Finite ι] [Nonempty ι]

                                                                                                 
                                                                              
                                                                                              
                                                                                               
                                         

                                                                                               
                                                                          

private lemma recovered_0
    {g : E → EReal} {x d : E}
    (hx : x ∈ interior (finite_domain g))
    (hdir : ∃ ℓ : ℝ, has_directional_derivative_at g x d (ℓ : EReal)) :
    Tendsto (fun t : ℝ ↦ g (x + t • d)) (𝓝[>] (0 : ℝ)) (𝓝 (g x)) := by
  first
  | exact _root_.branch_tendsto_right_of_has_directional_derivative_at
  | exact _root_.branch_tendsto_right_of_has_directional_derivative_at (g := g) (x := x) (d := d) (hx := hx) (hdir := hdir)
  | solve | apply _root_.branch_tendsto_right_of_has_directional_derivative_at <;> assumption
  | solve | symm; apply _root_.branch_tendsto_right_of_has_directional_derivative_at <;> assumption

#print axioms recovered_0
alias «branch_tendsto_right_of_has_directional_derivative_at» := recovered_0
omit [Nonempty ι] in

private lemma recovered_1
    (f : ι → E → EReal) (x d : E)
    (hx : x ∈ ⋂ i : ι, interior (finite_domain (f i)))
    (hdir : ∀ i : ι, ∃ ℓ : ℝ, has_directional_derivative_at (f i) x d (ℓ : EReal))
    (i j : ι) (hi : f i x = ⨆ k : ι, f k x) (hj : f j x ≠ ⨆ k : ι, f k x) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), f j (x + t • d) < f i (x + t • d) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Calculus.DirectionalDerivative.0.eventually_inactive_lt_active_branch")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Calculus.DirectionalDerivative.0.eventually_inactive_lt_active_branch") (f := f) (x := x) (d := d) (hx := hx) (hdir := hdir) (i := i) (j := j) (hi := hi) (hj := hj)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Calculus.DirectionalDerivative.0.eventually_inactive_lt_active_branch") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Calculus.DirectionalDerivative.0.eventually_inactive_lt_active_branch") <;> assumption

#print axioms recovered_1
alias «eventually_inactive_lt_active_branch» := recovered_1

private lemma recovered_2
    (f : ι → E → EReal) (x d : E) {t : ℝ} (ht : 0 < t) :
    (((iSup fun i : {i : ι // f i x = ⨆ j : ι, f j x} ↦ f i.1 (x + t • d)) -
          (⨆ j : ι, f j x)) / (t : EReal))
      =
      iSup
        (fun i : {i : ι // f i x = ⨆ j : ι, f j x} ↦
          (f i.1 (x + t • d) - f i.1 x) / (t : EReal)) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Calculus.DirectionalDerivative.0.active_iSup_quotient_eq_iSup_quotients")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Calculus.DirectionalDerivative.0.active_iSup_quotient_eq_iSup_quotients") (f := f) (x := x) (d := d) (t := t) (ht := ht)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Calculus.DirectionalDerivative.0.active_iSup_quotient_eq_iSup_quotients") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Calculus.DirectionalDerivative.0.active_iSup_quotient_eq_iSup_quotients") <;> assumption

#print axioms recovered_2
alias «active_iSup_quotient_eq_iSup_quotients» := recovered_2

private lemma recovered_3
    (f : ι → E → EReal) (x d : E)
    (hx : x ∈ ⋂ i : ι, interior (finite_domain (f i)))
    (hdir : ∀ i : ι, ∃ ℓ : ℝ, has_directional_derivative_at (f i) x d (ℓ : EReal)) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      (⨆ i : ι, f i (x + t • d)) =
        iSup (fun i : {i : ι // f i x = ⨆ j : ι, f j x} ↦ f i.1 (x + t • d)) := by
  first
  | exact _root_.eventually_iSup_eq_iSup_active_branches
  | exact _root_.eventually_iSup_eq_iSup_active_branches (f := f) (x := x) (d := d) (hx := hx) (hdir := hdir)
  | solve | apply _root_.eventually_iSup_eq_iSup_active_branches <;> assumption
  | solve | symm; apply _root_.eventually_iSup_eq_iSup_active_branches <;> assumption

#print axioms recovered_3
alias «eventually_iSup_eq_iSup_active_branches» := recovered_3

private theorem recovered_4
    (f : ι → E → EReal) (x d : E)
    (hx : x ∈ ⋂ i : ι, interior (finite_domain (f i)))
    (hdir : ∀ i : ι, ∃ ℓ : ℝ, has_directional_derivative_at (f i) x d (ℓ : EReal)) :
    directional_derivative (fun y ↦ ⨆ i : ι, f i y) x d =
      iSup
        (fun i : {i : ι // f i x = ⨆ j : ι, f j x} ↦
          directional_derivative (f i) x d) := by
  classical
  let supx : EReal := ⨆ j : ι, f j x
  let A : Type v := {i : ι // f i x = supx}
  obtain ⟨i0, hi0⟩ : ∃ i : ι, f i x = supx := by
    simpa [supx] using (exists_eq_ciSup_of_finite : ∃ i : ι, f i x = ⨆ j : ι, f j x)
  letI : Nonempty A := ⟨⟨i0, hi0⟩⟩
  letI : Fintype A := Fintype.ofFinite A
  have hactiveTendsto :
      Tendsto
        (fun t : ℝ ↦
          Finset.univ.sup
            (fun i : A ↦ (f i.1 (x + t • d) - f i.1 x) / (t : EReal)))
        (𝓝[>] (0 : ℝ))
        (𝓝 (Finset.univ.sup fun i : A ↦ directional_derivative (f i.1) x d)) := by
                                                                                        
    refine Tendsto.finset_sup_nhds_apply ?_
    intro i hi
    rcases hdir i.1 with ⟨ℓ, hℓ⟩
    simpa [directional_derivative_eq_of_has_directional_derivative_at hℓ] using hℓ
  have hactiveTendsto' :
      Tendsto
        (fun t : ℝ ↦
          iSup
            (fun i : A ↦
              (f i.1 (x + t • d) - f i.1 x) / (t : EReal)))
        (𝓝[>] (0 : ℝ))
        (𝓝 (iSup fun i : A ↦ directional_derivative (f i.1) x d)) := by
    simpa [Finset.sup_univ_eq_iSup] using hactiveTendsto
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := by
    simpa using (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))
  have hiSupEq :
      ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        (⨆ i : ι, f i (x + t • d)) = iSup (fun i : A ↦ f i.1 (x + t • d)) := by
    simpa [A, supx] using eventually_iSup_eq_iSup_active_branches f x d hx hdir
  have hquotEq :
      ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        (((⨆ i : ι, f i (x + t • d)) - (⨆ j : ι, f j x)) / (t : EReal))
          =
        iSup
          (fun i : A ↦
            (f i.1 (x + t • d) - f i.1 x) / (t : EReal)) := by
                                                                                      
    filter_upwards [hiSupEq, hpos] with t ht_sup ht_pos
    rw [ht_sup]
    simpa [A, supx] using active_iSup_quotient_eq_iSup_quotients f x d ht_pos
  have hhas :
      has_directional_derivative_at (fun y ↦ ⨆ i : ι, f i y) x d
        (iSup fun i : A ↦ directional_derivative (f i.1) x d) := by
                                                                                                 
    rw [has_directional_derivative_at]
    have hquotEq' :
        (fun t : ℝ ↦
          iSup
            (fun i : A ↦
              (f i.1 (x + t • d) - f i.1 x) / (t : EReal))) =ᶠ[𝓝[>] (0 : ℝ)]
          (fun t : ℝ ↦ (((⨆ i : ι, f i (x + t • d)) - (⨆ j : ι, f j x)) / (t : EReal))) := by
      exact hquotEq.mono fun t ht ↦ ht.symm
    simpa [supx] using Tendsto.congr' hquotEq' hactiveTendsto'
                                                                             
  simpa [A, supx] using directional_derivative_eq_of_has_directional_derivative_at hhas
#print axioms recovered_4
alias «directional_derivative_iSup_eq_iSup_active_indices_core» := recovered_4

theorem recovered_5
    (f : ι → E → EReal) (x d : E)
    (hproper : ∀ i : ι, IsProperExtendedRealFunction (f i))
    (hx : x ∈ ⋂ i : ι, interior (effective_domain (f i)))
    (hdir : ∀ i : ι, ∃ ℓ : ℝ, has_directional_derivative_at (f i) x d (ℓ : EReal)) :
    directional_derivative (fun y ↦ ⨆ i : ι, f i y) x d =
      iSup
        (fun i : {i : ι // f i x = ⨆ j : ι, f j x} ↦
          directional_derivative (f i) x d) := by
  first
  | exact _root_.directional_derivative_iSup_eq_iSup_active_indices_of_proper
  | exact _root_.directional_derivative_iSup_eq_iSup_active_indices_of_proper (f := f) (x := x) (d := d) (hproper := hproper) (hx := hx) (hdir := hdir)
  | solve | apply _root_.directional_derivative_iSup_eq_iSup_active_indices_of_proper <;> assumption
  | solve | symm; apply _root_.directional_derivative_iSup_eq_iSup_active_indices_of_proper <;> assumption

#print axioms recovered_5
alias «directional_derivative_iSup_eq_iSup_active_indices_of_proper» := recovered_5

theorem recovered_6
    (f : ι → E → EReal) (x d : E)
    (hx : x ∈ ⋂ i : ι, interior (finite_domain (f i)))
    (hdir : ∀ i : ι, ∃ ℓ : ℝ, has_directional_derivative_at (f i) x d (ℓ : EReal)) :
    directional_derivative (fun y ↦ ⨆ i : ι, f i y) x d =
      iSup
        (fun i :
          {i : ι // f i x = ⨆ j : ι, f j x} ↦
          directional_derivative (f i) x d) := by
  first
  | exact _root_.directional_derivative_iSup_eq_iSup_active_indices
  | exact _root_.directional_derivative_iSup_eq_iSup_active_indices (f := f) (x := x) (d := d) (hx := hx) (hdir := hdir)
  | solve | apply _root_.directional_derivative_iSup_eq_iSup_active_indices <;> assumption
  | solve | symm; apply _root_.directional_derivative_iSup_eq_iSup_active_indices <;> assumption

#print axioms recovered_6
alias «directional_derivative_iSup_eq_iSup_active_indices» := recovered_6
end



end Recovery_F_7c55427383e92aaf18123028
