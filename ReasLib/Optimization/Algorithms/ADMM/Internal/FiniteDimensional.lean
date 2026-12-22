/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Tactic
public import Mathlib.Topology.MetricSpace.Sequences
public import ReasLib.Analysis.Calculus.LeastSquares
public import ReasLib.Analysis.Convex.Subdifferential.Within.Basic
public import ReasLib.Analysis.Convex.Subdifferential.Within.ClosedGraph
public import ReasLib.Analysis.Convex.Subdifferential.Within.InnerProduct
public import ReasLib.Analysis.Convex.Subdifferential.Within.Real
public import ReasLib.Analysis.Normed.Convex
public import ReasLib.Analysis.Series.SummationByParts
public import ReasLib.Lean.PrivateAccess
public import ReasLib.Optimization.Algorithms.ADMM.EnergyConvergence
public import ReasLib.Optimization.Algorithms.ADMM.PotentialDescent
public import ReasLib.Optimization.Algorithms.ADMM.Scheme
import all ReasLib.Optimization.Algorithms.ADMM.Internal.Context
import all ReasLib.Optimization.Algorithms.ADMM.Internal.Estimates
import all ReasLib.Optimization.Algorithms.ADMM.Internal.Energy
import all ReasLib.Optimization.Algorithms.ADMM.Internal.Summability

/-!
# Finite-dimensional convergence of two-block ADMM

In finite dimensions, injectivity of both constraint maps gives bounded primal
iterates from bounds on their images. A convergent subsequence yields a KKT
point by residual convergence and closedness of the subdifferential graphs.
Centering the potential at that point upgrades subsequence convergence to
convergence of both full primal sequences and the multiplier sequence.
-/

noncomputable section

namespace ADMM
open Set InnerProductSpace Topology Filter InnerProduct Bornology Metric Real
open scoped Pointwise NNReal
section Hilbert
variable {E₁ E₂ F : Type*}
variable [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
variable [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
variable (admm : ConvexOrbit E₁ E₂ F)
variable (admm_kkt : KKTPoint admm)
namespace Proof
variable {admm admm_kkt}
local notation "f₁" => admm.f₁
local notation "f₂" => admm.f₂
local notation "A₁" => admm.A₁
local notation "A₂" => admm.A₂
local notation "b" => admm.b
local notation "x₁" => admm.x₁
local notation "x₂" => admm.x₂
local notation "y" => admm.y
local notation "τ" => admm.τ
local notation "ρ" => admm.ρ
local notation "x₁'" => admm_kkt.x₁
local notation "x₂'" => admm_kkt.x₂
local notation "y'" => admm_kkt.y
local notation "A₁†" => ContinuousLinearMap.adjoint A₁
local notation "A₂†" => ContinuousLinearMap.adjoint A₂
local notation "⟪" a₁ ", " a₂ "⟫" => @inner ℝ _ _ a₁ a₂
local notation "e₁" => ADMM.Proof.e₁ (admm := admm) (admm_kkt := admm_kkt)
local notation "e₂" => ADMM.Proof.e₂ (admm := admm) (admm_kkt := admm_kkt)
local notation "ey" => ADMM.Proof.ey (admm := admm) (admm_kkt := admm_kkt)
local notation "u" => ADMM.Proof.u (admm := admm) (admm_kkt := admm_kkt)
local notation "v" => ADMM.Proof.v (admm := admm) (admm_kkt := admm_kkt)
local notation "Ψ" => ADMM.Proof.Ψ (admm := admm) (admm_kkt := admm_kkt)
local notation "Φ" => ADMM.Proof.Φ (admm := admm) (admm_kkt := admm_kkt)
local notation "υ" => ADMM.Proof.υ (admm := admm)
local notation "M" => ADMM.Proof.M (admm := admm)

section FiniteDimensional
variable [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] [FiniteDimensional ℝ F]
include admm admm_kkt in private lemma open_mapping_e₁  (fullrank₁: Function.Injective admm.A₁):
      ∃ C > 0, ∀ n : ℕ, ‖e₁ n‖ ≤ C * ‖A₁ (e₁ n)‖ := by
   rcases inv_bounded₂ A₁ fullrank₁ with ⟨C, ⟨C_pos,hh⟩⟩
   use C; constructor
   ·  exact C_pos
   ·  intro n; exact hh (e₁ n)

include admm admm_kkt in private lemma open_mapping_e₂  (fullrank₂: Function.Injective admm.A₂):
      ∃ C > 0, ∀ n : ℕ, ‖e₂ n‖ ≤ C * ‖A₂ (e₂ n)‖ := by
   rcases inv_bounded₂ A₂ fullrank₂ with ⟨C, ⟨C_pos,hh⟩⟩
   use C; constructor
   ·  exact C_pos
   ·  intro n; exact hh (e₂ n)

include admm admm_kkt in private lemma x₁_isBounded'  (fullrank₁: Function.Injective admm.A₁): ∃ (r : ℝ), (range x₁) ⊆ ball 0 r := by
   rcases (A₁e₁_isBounded' (admm := admm) (admm_kkt := admm_kkt)) with ⟨bound, h₁⟩
   rcases (open_mapping_e₁ (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ with ⟨C, ⟨C_pos, h₂⟩⟩
   rw [range] at h₁
   use C * bound + ‖x₁'‖; intro x hx; rw [range] at hx; simp at hx
   rcases hx with ⟨n,eq⟩
   have A₁e₁_bd : ‖A₁ (e₁ n)‖ < bound := by
      have : A₁ (e₁ n) ∈ {x | ∃ n, A₁ (e₁ n) = x} := by simp
      have : A₁ (e₁ n) ∈ ball 0 bound := by tauto
      simp at this; exact this
   rw [← eq]; simp
   calc
      _ = ‖(x₁ n - x₁') + x₁'‖ := by rw [add_comm, add_sub, add_comm, add_sub_assoc, sub_self, add_zero]
      _ ≤ ‖x₁ n - x₁'‖ + ‖x₁'‖ := by apply norm_add_le
      _ = ‖e₁ n‖ + ‖x₁'‖ := by rw [ADMM.Proof.e₁]
      _ ≤ C * ‖A₁ (e₁ n)‖ + ‖x₁'‖ := by linarith [h₂ n]
      _ < C * bound + ‖x₁'‖ := by linarith [mul_lt_mul_of_pos_left A₁e₁_bd C_pos]

include admm admm_kkt in private lemma x₁_isBounded  (fullrank₁: Function.Injective admm.A₁):
      IsBounded (range x₁) :=
   (isBounded_iff_subset_ball 0).2 ((x₁_isBounded' (admm := admm) (admm_kkt := admm_kkt)) fullrank₁)

include admm admm_kkt in private lemma x₂_isBounded'  (fullrank₂: Function.Injective admm.A₂):
      ∃ (r : ℝ), (range x₂ ) ⊆ ball 0 r := by
   rcases (A₂e₂_isBounded' (admm := admm) (admm_kkt := admm_kkt)) with ⟨bound, h₁⟩
   rcases (open_mapping_e₂ (admm := admm) (admm_kkt := admm_kkt)) fullrank₂ with ⟨C, ⟨C_pos, h₂⟩⟩
   rw [range] at h₁
   use C * bound + ‖x₂'‖; intro x hx; rw [range] at hx; simp at hx
   rcases hx with ⟨n,eq⟩
   have A₂e₂_bd : ‖A₂ (e₂ n)‖ < bound := by
      have : A₂ (e₂ n) ∈ {x | ∃ n, A₂ (e₂ n) = x} := by simp
      have : A₂ (e₂ n) ∈ ball 0 bound := by tauto
      simp at this; exact this
   rw [← eq]; simp
   calc
      _ = ‖(x₂ n - x₂') + x₂'‖ := by rw [add_comm, add_sub, add_comm, add_sub_assoc, sub_self, add_zero]
      _ ≤ ‖x₂ n - x₂'‖ + ‖x₂'‖ := by apply norm_add_le
      _ = ‖e₂ n‖ + ‖x₂'‖ := by rw [ADMM.Proof.e₂]
      _ ≤ C * ‖A₂ (e₂ n)‖ + ‖x₂'‖ := by linarith [h₂ n]
      _ < C * bound + ‖x₂'‖ := by linarith [mul_lt_mul_of_pos_left A₂e₂_bd C_pos]

include admm admm_kkt in private lemma x₂_isBounded  (fullrank₂: Function.Injective admm.A₂):
      IsBounded (range x₂) :=
   (isBounded_iff_subset_ball 0).2 ((x₂_isBounded' (admm := admm) (admm_kkt := admm_kkt)) fullrank₂)

include admm admm_kkt in private lemma y_isBounded'  :
      ∃ (r : ℝ), (range y) ⊆ ball 0 r := by
   rcases (ey_isBounded' (admm := admm) (admm_kkt := admm_kkt)) with ⟨bound, h⟩
   use bound + ‖y'‖; intro x hx; rw [range] at hx h; simp at hx; simp
   rcases hx with ⟨n,eq⟩; rw [← eq]
   have ey_bd : ‖ey n‖ < bound := by
      have : ey n ∈ {x | ∃ n, ey n = x} := by simp
      have : ey n ∈ ball 0 bound := by tauto
      simp at this; exact this
   calc
      _ = ‖(y n) - y' + y'‖ := by rw [add_comm, add_sub, add_comm, add_sub_assoc, sub_self, add_zero]
      _ ≤ ‖y n - y'‖ + ‖y'‖ := by apply norm_add_le
      _ = ‖ey n‖ + ‖y'‖ := by rw [ADMM.Proof.ey]
      _ < bound + ‖y'‖ := by linarith

include admm admm_kkt in private lemma y_isBounded  :  IsBounded (range y) :=
   (isBounded_iff_subset_ball 0).2  (y_isBounded' (admm := admm) (admm_kkt := admm_kkt))

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] [FiniteDimensional ℝ F] in
private lemma times_eq : (range (fun n => (x₁ n,  x₂ n, y n ) ))
⊆  (range x₁) ×ˢ  (range x₂) ×ˢ (range y) := by
   simp [range]
   intro x hx
   dsimp at hx
   simp only [mem_prod, mem_ofPred_eq]
   rcases hx with ⟨n , hn⟩
   have h1 : x₁ n = x.1 := hn.symm ▸ rfl
   have h2 : x₂ n = x.2.1 := hn.symm ▸ rfl
   have h3 : y  n = x.2.2 := hn.symm ▸ rfl
   exact ⟨ ⟨ n , h1 ⟩, ⟨ n , h2 ⟩, ⟨ n , h3 ⟩⟩

include admm admm_kkt in private lemma xy_isBounded
      (fullrank₁: Function.Injective admm.A₁) (fullrank₂: Function.Injective admm.A₂):
      IsBounded (range (fun n => (x₁ n,  x₂ n, y n ) )) := by
   apply IsBounded.subset
   apply IsBounded.prod ((x₁_isBounded (admm := admm) (admm_kkt := admm_kkt)) fullrank₁)
   apply IsBounded.prod ((x₂_isBounded (admm := admm) (admm_kkt := admm_kkt)) fullrank₂) (y_isBounded (admm := admm) (admm_kkt := admm_kkt))
   apply times_eq

private structure Converge_Subseq  where
   x₁'' : E₁
   x₂'' : E₂
   y''  : F
   φ    : ℕ → ℕ
   hphi:StrictMono φ
   hconverge:Tendsto (fun n => (x₁ (φ n),  x₂ (φ n), y (φ n))) atTop (𝓝 (x₁'' , x₂'' , y''))

private def Subseq
      (fullrank₁: Function.Injective admm.A₁) (fullrank₂: Function.Injective admm.A₂): Converge_Subseq (admm := admm) := by
   let x := tendsto_subseq_of_bounded ((xy_isBounded (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂)
      (inSet (fun n => (x₁ n,  x₂ n, y n )) )
   choose x hx using x
   choose φ hphi1 using hx.2
   exact
      {
         x₁'' := x.1
         x₂'' := x.2.1
         y''  := x.2.2
         φ   := φ
         hphi:= hphi1.1
         hconverge:=hphi1.2
      }

variable (fullrank₁: Function.Injective admm.A₁) (fullrank₂: Function.Injective admm.A₂)
-- Subsequence mapping
local notation "φ" => Converge_Subseq.φ ((Subseq (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂)

-- The limit of the subsequence
local notation "x₁''" => Converge_Subseq.x₁'' ((Subseq (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂)
local notation "x₂''" => Converge_Subseq.x₂'' ((Subseq (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂)
local notation "y''"  => Converge_Subseq.y'' ((Subseq (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂)

-- The subsequence mapping is strictly increasing

include admm admm_kkt in private lemma hphi_StrictMono  : StrictMono φ := ((Subseq (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂).hphi

--lim_{n → ∞} (uₙ ,vₙ ) = 0 -> lim_{n → ∞} uₙ  = 0

include admm admm_kkt in private lemma admm_nhds_prod_eq  : 𝓝 (x₁'' , x₂'' , y'') = 𝓝 x₁'' ×ˢ 𝓝 x₂'' ×ˢ 𝓝 y'' := by
   rw[nhds_prod_eq,nhds_prod_eq]

include admm admm_kkt in private lemma hconverge   : Tendsto (fun n => (x₁ (φ n),  x₂ (φ n), y (φ n)))
    atTop (𝓝 x₁'' ×ˢ 𝓝 x₂'' ×ˢ 𝓝 y''):=by
   have := ((Subseq (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂).hconverge
   rw[(admm_nhds_prod_eq (admm := admm) (admm_kkt := admm_kkt))] at this
   exact this

include admm admm_kkt in private lemma x₁_subseq_converge  : Tendsto (fun n => (x₁ (φ n)))  atTop (𝓝 x₁'') :=
   (Filter.tendsto_prod_iff'.1 ((hconverge (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂)).1

include admm admm_kkt in private lemma x₂_subseq_converge  : Tendsto (fun n => (x₂ (φ n)))  atTop (𝓝 x₂'') :=
   (Filter.tendsto_prod_iff'.1 (Filter.tendsto_prod_iff'.1 ((hconverge (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂)).2).1

include admm admm_kkt in private lemma y_subseq_converge   : Tendsto (fun n => (y (φ n)))  atTop (𝓝 y'') :=
   (Filter.tendsto_prod_iff'.1 (Filter.tendsto_prod_iff'.1 ((hconverge (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂)).2).2

private def φ₁'  : ℕ → ℕ+ := by
   intro n
   exact (φ (n + 1)).toPNat'

local notation "φ₁" => (φ₁' (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂

include admm admm_kkt in private lemma φ₁_equ   : ∀ n : ℕ , φ₁ n = φ (n + 1) := by
   intro n
   have : φ (n + 1) > 0 := by
      calc φ (n + 1)
         _ ≥ n + 1  := StrictMono.id_le ((hphi_StrictMono (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂) (n + 1)
         _ > 0      :=by linarith
   exact Nat.sub_one_add_one_eq_of_pos this

-- lim_{ n → ∞} x_n  = x =>  lim_{ n → ∞} x_{n+1}  = x

include admm admm_kkt in private lemma x₁_subseq_converge'  : Tendsto (fun n => (x₁ (φ₁ n)))  atTop (𝓝 x₁'') :=by
   have : (fun n => x₁ (φ₁ n)) = (fun n => (x₁ (φ (n+1)))) :=by
      ext n;rw[(φ₁_equ (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂ n]
   rw[this , Filter.tendsto_add_atTop_iff_nat (f := (fun n ↦ x₁ (φ n)) ) 1]
   apply (x₁_subseq_converge (admm := admm) (admm_kkt := admm_kkt))

include admm admm_kkt in private lemma x₂_subseq_converge'   : Tendsto (fun n => (x₂ (φ₁ n)))  atTop (𝓝 x₂'') :=by
   have : (fun n => x₂ (φ₁ n)) = (fun n => (x₂ (φ (n+1)))) :=by
      ext n;rw[(φ₁_equ (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂ n]
   rw[this , Filter.tendsto_add_atTop_iff_nat (f := (fun n ↦ x₂ (φ n)) ) 1]
   apply (x₂_subseq_converge (admm := admm) (admm_kkt := admm_kkt))

/- ADMMCluster proof stage. -/

section
-- Subsequence mapping

-- The limit of the subsequence

include admm admm_kkt in private lemma y_subseq_converge'  : Tendsto (fun n => (y (φ₁ n))) atTop (𝓝 y'') := by
   have : (fun n => y (φ₁ n)) = (fun n => (y (φ (n+1)))) := by
      ext n; rw [(φ₁_equ (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂ n]
   rw[this , Filter.tendsto_add_atTop_iff_nat (f := (fun n ↦ y (φ n)) ) 1]
   apply (y_subseq_converge (admm := admm) (admm_kkt := admm_kkt))

include admm admm_kkt in private lemma sub_Seq_converge_zero₁  : Tendsto (fun n => A₁ (e₁ (φ₁ n)) + A₂ (e₂ (φ₁ n)))
    atTop (𝓝 0) := by
   apply Filter.tendsto_iff_seq_tendsto.1 (Seq_converge_zero₁ (admm := admm) (admm_kkt := admm_kkt))
   apply StrictMono.tendsto_atTop
   have : (fun n => (Int.toNat (φ₁ n))) = (fun n => (φ (n+1))) := by
      ext n; rw [(φ₁_equ (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂ n]; simp
   simp at this; rw [this]
   apply StrictMono.comp
   · apply (hphi_StrictMono (admm := admm) (admm_kkt := admm_kkt))
   · simp [StrictMono]

-- A₁ (x₁ (φ₁ n)) + A₂ (x₂ (φ₁ n)) - b → 0

include admm admm_kkt in private lemma sub_Seq_converge_zero₂  : Tendsto (fun n => A₁ (x₁ (φ₁ n)) + A₂ (x₂ (φ₁ n)) - b) atTop (𝓝 0) := by
   apply Filter.tendsto_iff_seq_tendsto.1 (Seq_converge_zero₂ (admm := admm) (admm_kkt := admm_kkt))
   apply StrictMono.tendsto_atTop
   have : (fun n => (Int.toNat (φ₁ n))) = (fun n => (φ (n+1))) := by
      ext n; rw [(φ₁_equ (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂ n]; simp
   simp at this; rw [this]
   apply StrictMono.comp
   · apply (hphi_StrictMono (admm := admm) (admm_kkt := admm_kkt))
   · simp [StrictMono]

-- A₂ (x₂ ((φ₁ n) + 1) - x₂ (φ₁ n)) → 0

include admm admm_kkt in private lemma sub_Seq_converge_zero₃  : Tendsto (fun n => A₂ (x₂ ((φ₁ n) + 1) - x₂ (φ₁ n))) atTop (𝓝 0) := by
   apply Filter.tendsto_iff_seq_tendsto.1 (Seq_converge_zero₃ (admm := admm) (admm_kkt := admm_kkt))
   apply StrictMono.tendsto_atTop
   have : (fun n => (Int.toNat (φ₁ n))) = (fun n => (φ (n+1))) := by
      ext n; rw [(φ₁_equ (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂ n]; simp
   simp at this; rw [this]
   apply StrictMono.comp
   · apply (hphi_StrictMono (admm := admm) (admm_kkt := admm_kkt))
   · simp [StrictMono]

-- The difference between this lemma and the one above is the change of sub-script.
-- A₂ (x₂ (φ₁ n) - x₂ ((φ₁ n) - 1)) → 0

include admm admm_kkt in private lemma sub_Seq_converge_zero₃'  : Tendsto (fun n => A₂ (x₂ (φ₁ n) - x₂ ((φ₁ n) - 1))) atTop (𝓝 0) := by
   apply Filter.tendsto_iff_seq_tendsto.1 (Seq_converge_zero₃ (admm := admm) (admm_kkt := admm_kkt))
   apply StrictMono.tendsto_atTop
   simp; rw [StrictMono]; intro n₁ n₂ h
   have h₁: φ (n₁ + 1) < φ (n₂ + 1) := by apply (hphi_StrictMono (admm := admm) (admm_kkt := admm_kkt)); linarith
   have hn₁: φ (n₁ + 1) ≥ 1 := by
      calc
         _ ≥ n₁ + 1 := by apply StrictMono.id_le ((hphi_StrictMono (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂)
         _ ≥ 1 := by linarith
   apply Nat.sub_lt_sub_right hn₁ h₁

-- (( 1 - τ) * ρ ) • (A₁ (e₁ (φ₁ n)) + A₂ (e₂ (φ₁ n))) → 0

include admm admm_kkt in private lemma const_smul_subseq₁  : Tendsto (fun n => (( 1 - τ) * ρ ) • (A₁ (e₁ (φ₁ n)) + A₂ (e₂ (φ₁ n)))) atTop (𝓝 0) := by
   rw [← smul_zero (( 1 - τ) * ρ )]
   apply Filter.Tendsto.const_smul ((sub_Seq_converge_zero₁ (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂) (( 1 - τ) * ρ)

-- ρ • A₂ (x₂ ((φ₁ n) - 1) - x₂ (φ₁ n)) → 0

include admm admm_kkt in private lemma const_smul_subseq₂  : Tendsto (fun n => ρ • A₂ (x₂ ((φ₁ n) - 1) - x₂ (φ₁ n))) atTop (𝓝 0) := by
   have : (fun n => ρ • A₂ (x₂ ((φ₁ n) - 1) - x₂ (φ₁ n))) = (fun n => (-ρ) • A₂ (x₂ (φ₁ n) - x₂ ((φ₁ n) - 1))) := by
      ext n
      calc
         _ = ρ • (-1) • A₂ (x₂ (φ₁ n) - x₂ ((φ₁ n) - 1)) := by simp
         _ = (-ρ) • A₂ (x₂ (φ₁ n) - x₂ ((φ₁ n) - 1)) := by
            rw [smul_comm, neg_one_smul]; simp
   rw [this, ← smul_zero (-ρ)]
   apply Filter.Tendsto.const_smul ((sub_Seq_converge_zero₃' (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂)

-- u (φ₁ n) converges to (- A₁† y'')

include admm admm_kkt in private lemma u_subseq_converge  : Tendsto (fun n => u (φ₁ n)) atTop (𝓝 (- A₁† y'')) := by
   have : (fun n => u (φ₁ n)) = (fun n => - A₁† ((y (φ₁ n)) + (( 1 - τ) * ρ ) • (A₁ (e₁ (φ₁ n))
         + A₂ (e₂ (φ₁ n))) + ρ • (A₂ (x₂ ((φ₁ n) - 1) - x₂ (φ₁ n))))) := by
      funext n; rw [ADMM.Proof.u]
   rw [this]
   have : Tendsto (fun n => (y (φ₁ n)) + (( 1 - τ) * ρ ) • (A₁ (e₁ (φ₁ n))
         + A₂ (e₂ (φ₁ n)))) atTop (𝓝 y'') := by
      rw [← add_zero y'']
      apply Filter.Tendsto.add ((y_subseq_converge' (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂) ((const_smul_subseq₁ (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂)
   have h: Tendsto (fun n => (y (φ₁ n)) + (( 1 - τ) * ρ ) • (A₁ (e₁ (φ₁ n))
         + A₂ (e₂ (φ₁ n))) + ρ • (A₂ (x₂ ((φ₁ n) - 1) - x₂ (φ₁ n)))) atTop (𝓝 y'') := by
      rw [← add_zero y'']
      apply Filter.Tendsto.add (this) ((const_smul_subseq₂ (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂)
   have : Tendsto (- A₁†) (𝓝 y'') (𝓝 (- A₁† y'')) := by apply Continuous.tendsto; apply ContinuousLinearMap.continuous
   apply Filter.tendsto_iff_seq_tendsto.1 this; apply h

-- v (φ₁ n) converges to (- A₂† y'')

include admm admm_kkt in private lemma v_subseq_converge  : Tendsto (fun n => v (φ₁ n)) atTop (𝓝 (- A₂† y'')) := by
   have : (fun n => v (φ₁ n)) = (fun n => - A₂† (y (φ₁ n) + (( 1 - τ) * ρ ) • (A₁ (e₁ (φ₁ n)) + A₂ (e₂ (φ₁ n))))) := by
      funext n; rw [ADMM.Proof.v]
   rw [this]
   have h: Tendsto (fun n => (y (φ₁ n) + (( 1 - τ) * ρ ) • (A₁ (e₁ (φ₁ n)) + A₂ (e₂ (φ₁ n))))) atTop (𝓝  y'') := by
      rw [← add_zero y'']
      apply Filter.Tendsto.add ((y_subseq_converge' (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂) ((const_smul_subseq₁ (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂)
   have : Tendsto (- A₂†) (𝓝 y'') (𝓝 (- A₂† y'')) := by apply Continuous.tendsto; apply ContinuousLinearMap.continuous
   apply Filter.tendsto_iff_seq_tendsto.1 this; apply h

-- (nonempty : ∀ (n : ℕ), g n ∈ SubderivAt f (x n)) (lscf : LowerSemicontinuous f)
-- (x_converge : Tendsto x atTop (𝓝 x')) (g_converge : Tendsto g atTop (𝓝 g'))

include admm admm_kkt in private lemma A₁'y_inthesubgradient  : - A₁† y'' ∈ SubderivAt f₁ x₁'':=
   Image_subgradient_closed (fun n ↦ (u_inthesubgradient (admm := admm) (admm_kkt := admm_kkt)) (φ₁ n)) admm.lscf₁
   ((x₁_subseq_converge' (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂) ((u_subseq_converge (admm := admm) (admm_kkt := admm_kkt))   fullrank₁ fullrank₂)

include admm admm_kkt in private lemma A₂'y_inthesubgradient   : - A₂† y'' ∈ SubderivAt f₂ x₂'':=
   Image_subgradient_closed (fun n => (v_inthesubgradient (admm := admm) (admm_kkt := admm_kkt)) (φ₁ n)) admm.lscf₂
   ((x₂_subseq_converge' (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂) ((v_subseq_converge (admm := admm) (admm_kkt := admm_kkt))   fullrank₁ fullrank₂)

-- lim ‖ x_n ‖ = ‖ lim x_n ‖

include admm admm_kkt in private lemma Satisfying_equational_constraint1'  : Tendsto A₁ (𝓝 x₁'') (𝓝 (A₁ x₁'')) := by
   apply Continuous.tendsto
   apply ContinuousLinearMap.continuous

include admm admm_kkt in private lemma Satisfying_equational_constraint1  :
Tendsto (fun n => A₁ (x₁ (φ n))) atTop (𝓝 (A₁ x₁'')) := by
   apply tendsto_iff_seq_tendsto.1 ((Satisfying_equational_constraint1' (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂) (x₁ ∘ φ)
   apply tendsto_iff_seq_tendsto.1 ((x₁_subseq_converge (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂)
   apply StrictMono.tendsto_atTop
   apply strictMono_id

include admm admm_kkt in private lemma Satisfying_equational_constraint2'  : Tendsto A₂ (𝓝 x₂'') (𝓝 (A₂ x₂'')) := by
   apply Continuous.tendsto
   apply ContinuousLinearMap.continuous

include admm admm_kkt in private lemma Satisfying_equational_constraint2  :
Tendsto (fun n => A₂ (x₂ (φ n))) atTop (𝓝 (A₂ x₂'')) := by
   apply tendsto_iff_seq_tendsto.1 ((Satisfying_equational_constraint2' (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂) (x₂ ∘ φ)
   apply tendsto_iff_seq_tendsto.1 ((x₂_subseq_converge (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂)
   apply StrictMono.tendsto_atTop
   apply strictMono_id

include admm admm_kkt in private lemma Satisfying_equational_constraint'  :
Tendsto (fun n => ‖A₁ (x₁ (φ n)) + A₂ (x₂ (φ n)) - b‖) atTop (𝓝 ‖(A₁ x₁'') + (A₂ x₂'') - admm.b‖)
:= by
   apply Tendsto.norm
   apply Tendsto.sub_const
   apply Tendsto.add
   apply (Satisfying_equational_constraint1 (admm := admm) (admm_kkt := admm_kkt))
   apply (Satisfying_equational_constraint2 (admm := admm) (admm_kkt := admm_kkt))

include admm admm_kkt in private lemma subconverge_zero₂  : Tendsto (fun n =>  ‖A₁ (x₁ (φ n)) + A₂ (x₂ (φ n)) - b‖)  atTop (𝓝 0)
:= by
   apply tendsto_iff_seq_tendsto.1 (converge_zero₂ (admm := admm) (admm_kkt := admm_kkt))
   apply StrictMono.tendsto_atTop
   apply (hphi_StrictMono (admm := admm) (admm_kkt := admm_kkt))

include admm admm_kkt in private lemma Satisfying_equational_constraint_norm  :
      ‖(A₁ x₁'') + (A₂ x₂'') - admm.b‖ = 0 := by
   apply tendsto_nhds_unique ((Satisfying_equational_constraint' (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂)
   apply (subconverge_zero₂ (admm := admm) (admm_kkt := admm_kkt))

include admm admm_kkt in private lemma Satisfying_equational_constraint  :
      (A₁ x₁'') + (A₂ x₂'') = admm.b := by
   have h1 := (Satisfying_equational_constraint_norm (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂
   apply norm_eq_zero.1 at h1
   apply eq_of_sub_eq_zero h1

include admm admm_kkt in private lemma Iskktpair  : Convex_KKT x₁'' x₂'' y'' admm :=
   {
      subgrad₁ :=(A₁'y_inthesubgradient (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂
      subgrad₂ :=(A₂'y_inthesubgradient (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂
      eq       :=(Satisfying_equational_constraint (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂
   }

end

-- Subsequence mapping

-- The point of the subsequence convergence

private def admm_kkt₁  :  KKTPoint admm :=
   KKTPoint.mk x₁''  x₂''  y'' ((Iskktpair (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂)

-- e₁ (φ n) → 0
-- x₁ (φ n) → (admm_kkt₁ fullrank₁ fullrank₂).x₁ = x₁''

/- ADMMConvergence proof stage. -/

-- Subsequence mapping

-- The limit of the subsequence

section SelectedCenter
/-- The selected subsequence limit is fixed throughout the terminal argument. -/
local notation "e₁★" => ADMM.Proof.e₁ (admm := admm) (admm_kkt := (admm_kkt₁ (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂))
local notation "e₂★" => ADMM.Proof.e₂ (admm := admm) (admm_kkt := (admm_kkt₁ (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂))
local notation "ey★" => ADMM.Proof.ey (admm := admm) (admm_kkt := (admm_kkt₁ (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂))
local notation "u★" => ADMM.Proof.u (admm := admm) (admm_kkt := (admm_kkt₁ (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂))
local notation "v★" => ADMM.Proof.v (admm := admm) (admm_kkt := (admm_kkt₁ (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂))
local notation "Ψ★" => ADMM.Proof.Ψ (admm := admm) (admm_kkt := (admm_kkt₁ (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂))
local notation "Φ★" => ADMM.Proof.Φ (admm := admm) (admm_kkt := (admm_kkt₁ (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂))

include admm admm_kkt in private lemma e₁_subseq_converge_zero :
      Tendsto (e₁★ ∘ φ) atTop (𝓝 0) := by
   have h₁: Tendsto (fun n => (x₁ ∘ φ) n - x₁'') atTop (𝓝 0) := by
      apply tendsto_sub_nhds_zero_iff.2; apply (x₁_subseq_converge (admm := admm) (admm_kkt := admm_kkt))
   have h₂: (fun n => (x₁ ∘ φ) n - x₁'') = (fun n => e₁★ (φ n)) := by
      funext n; rw [ADMM.Proof.e₁]; simp [admm_kkt₁]
   rw [h₂] at h₁; apply h₁

-- e₂ (φ n) → 0
-- x₂ (φ n) → (admm_kkt₁ fullrank₁ fullrank₂).x₂ = x₂''

include admm admm_kkt in private lemma e₂_subseq_converge_zero :
      Tendsto (e₂★ ∘ φ) atTop (𝓝 0) := by
   have h₁: Tendsto (fun n => (x₂ ∘ φ) n - x₂'') atTop (𝓝 0) := by
      apply tendsto_sub_nhds_zero_iff.2; apply (x₂_subseq_converge (admm := admm) (admm_kkt := admm_kkt))
   have h₂: (fun n => (x₂ ∘ φ) n - x₂'') = (fun n => e₂★ (φ n)) := by
      funext n; rw [ADMM.Proof.e₂]; simp [admm_kkt₁]
   rw [h₂] at h₁; apply h₁

-- e₂ (φ n) → 0
-- y (φ n) → (admm_kkt₁ fullrank₁ fullrank₂).y = y''

include admm admm_kkt in private lemma ey_subseq_converge_zero :
      Tendsto (ey★ ∘ φ) atTop (𝓝 0) := by
   have h₁: Tendsto (fun n => (y ∘ φ) n - y'') atTop (𝓝 0) := by
      apply tendsto_sub_nhds_zero_iff.2; apply (y_subseq_converge (admm := admm) (admm_kkt := admm_kkt))
   have h₂: (fun n => (y ∘ φ) n - y'') = (fun n => ey★ (φ n)) := by
      funext n; rw [ADMM.Proof.ey]; simp [admm_kkt₁]
   rw [h₂] at h₁; apply h₁

-- ‖ey (φ n)‖ → 0

include admm admm_kkt in private lemma nrm_ey_subseq_converge_zero :
      Tendsto (fun n => ‖ey★ (φ n)‖) atTop (𝓝 0) := by
   apply tendsto_zero_iff_norm_tendsto_zero.1; apply (ey_subseq_converge_zero (admm := admm) (admm_kkt := admm_kkt))

-- ‖ey (φ n)‖^2 → 0

include admm admm_kkt in private lemma sqnrm_ey_subseq_converge_zero :
      Tendsto (fun n => ‖ey★ (φ n)‖^2) atTop (𝓝 0) := by
   rw [← zero_pow]; apply Filter.Tendsto.pow ; apply (nrm_ey_subseq_converge_zero (admm := admm) (admm_kkt := admm_kkt)); linarith

-- (1 / (τ * ρ)) * ‖ey (φ n)‖^2 → 0

include admm admm_kkt in private lemma const_sqnrm_ey_subseq_converge_zero :
      Tendsto (fun n => (1 / (τ * ρ)) * ‖ey★ (φ n)‖^2) atTop (𝓝 0) := by
   rw [← mul_zero]
   apply Filter.Tendsto.const_mul (1 / (τ * ρ)) ((sqnrm_ey_subseq_converge_zero (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂)

-- A₁ (e₁ (φ n)) → 0

include admm admm_kkt in private lemma A₁e₁_subseq_converge_zero :
      Tendsto (fun n => A₁ (e₁★ (φ n))) atTop (𝓝 0) := by
   have h₁: Tendsto A₁ (𝓝 0) (𝓝 (A₁ 0)) := by
      apply Continuous.tendsto; apply ContinuousLinearMap.continuous
   simp at h₁; apply Filter.tendsto_iff_seq_tendsto.1 h₁; apply (e₁_subseq_converge_zero (admm := admm) (admm_kkt := admm_kkt))

-- A₂ (e₂ (φ n)) → 0

include admm admm_kkt in private lemma A₂e₂_subseq_converge_zero :
      Tendsto (fun n => A₂ (e₂★ (φ n))) atTop (𝓝 0) := by
   have h₁: Tendsto A₂ (𝓝 0) (𝓝 (A₂ 0)) := by
      apply Continuous.tendsto; apply ContinuousLinearMap.continuous
   simp at h₁; apply Filter.tendsto_iff_seq_tendsto.1 h₁; apply (e₂_subseq_converge_zero (admm := admm) (admm_kkt := admm_kkt))

-- ‖A₂ (e₂ (φ n))‖ → 0

include admm admm_kkt in private lemma nrm_A₂e₂_subseq_converge_zero :
      Tendsto (fun n => ‖A₂ (e₂★ (φ n))‖) atTop (𝓝 0) := by
   apply tendsto_zero_iff_norm_tendsto_zero.1; apply (A₂e₂_subseq_converge_zero (admm := admm) (admm_kkt := admm_kkt))

-- ‖A₂ (e₂ (φ n))‖^2 → 0

include admm admm_kkt in private lemma sqnrm_A₂e₂_subseq_converge_zero :
      Tendsto (fun n => ‖A₂ (e₂★ (φ n))‖^2) atTop (𝓝 0) := by
   rw [← zero_pow]; apply Filter.Tendsto.pow ; apply (nrm_A₂e₂_subseq_converge_zero (admm := admm) (admm_kkt := admm_kkt)); linarith

-- ρ * ‖A₂ (e₂ (φ n))‖^2 → 0

include admm admm_kkt in private lemma const_sqnrm_A₂e₂_subseq_converge_zero :
      Tendsto (fun n => ρ * ‖A₂ (e₂★ (φ n))‖^2) atTop (𝓝 0) := by
   rw [← mul_zero]
   apply Filter.Tendsto.const_mul ρ ((sqnrm_A₂e₂_subseq_converge_zero (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂)

-- A₁ (e₁ (φ n)) + A₂ (e₂ (φ n)) → 0

include admm admm_kkt in private lemma A₁e₁_A₂e₂_subseq_converge_zero :
      Tendsto (fun n => A₁ (e₁★ (φ n)) + A₂ (e₂★ (φ n))) atTop (𝓝 0) := by
   rw [← add_zero 0]
   apply Tendsto.add ((A₁e₁_subseq_converge_zero (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂) ((A₂e₂_subseq_converge_zero (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂)

-- ‖A₁ (e₁ (φ n)) + A₂ (e₂ (φ n))‖ → 0

include admm admm_kkt in private lemma nrm_A₁e₁_A₂e₂_subseq_converge_zero :
      Tendsto (fun n => ‖A₁ (e₁★ (φ n)) + A₂ (e₂★ (φ n))‖) atTop (𝓝 0) := by
   apply tendsto_zero_iff_norm_tendsto_zero.1; apply (A₁e₁_A₂e₂_subseq_converge_zero (admm := admm) (admm_kkt := admm_kkt))

-- ‖A₁ (e₁ (φ n)) + A₂ (e₂ (φ n))‖^2 → 0

include admm admm_kkt in private lemma sqnrm_A₁e₁_A₂e₂_subseq_converge_zero:
      Tendsto (fun n => ‖A₁ (e₁★ (φ n)) + A₂ (e₂★ (φ n))‖^2) atTop (𝓝 0) := by
   rw [← zero_pow]; apply Filter.Tendsto.pow ; apply (nrm_A₁e₁_A₂e₂_subseq_converge_zero (admm := admm) (admm_kkt := admm_kkt)); linarith

-- ((max (1-τ) (1-(1/τ)))*ρ) * ‖A₁ (e₁ (φ n)) + A₂ (e₂ (φ n))‖^2 → 0

include admm admm_kkt in private lemma const_sqnrm_A₁e₁_A₂e₂_subseq_converge_zero :
      Tendsto (fun n => ((max (1-τ) (1-(1/τ)))*ρ) * ‖A₁ (e₁★ (φ n)) + A₂ (e₂★ (φ n))‖^2) atTop (𝓝 0) := by
   rw [← mul_zero]
   apply Filter.Tendsto.const_mul ((max (1-τ) (1-(1/τ)))*ρ) ((sqnrm_A₁e₁_A₂e₂_subseq_converge_zero (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂)

-- Φ (φ n) → 0

include admm admm_kkt in private lemma Φ_subseq_converge_zero :
      Tendsto (fun n => Φ★ (φ n)) atTop (𝓝 0) := by
   have h_add: Tendsto (fun n => (1 / (τ * ρ)) * ‖ey★ (φ n)‖^2 + ρ * ‖A₂ (e₂★ (φ n))‖^2) atTop (𝓝 0) := by
      rw [← zero_add 0]
      apply Tendsto.add ((const_sqnrm_ey_subseq_converge_zero (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂) ((const_sqnrm_A₂e₂_subseq_converge_zero (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂)
   have h_add': Tendsto (fun n => (1 / (τ * ρ)) * ‖ey★ (φ n)‖^2 + ρ * ‖A₂ (e₂★ (φ n))‖^2 + ((max (1-τ) (1-(1/τ)))*ρ) * ‖A₁ (e₁★ (φ n)) + A₂ (e₂★ (φ n))‖^2) atTop (𝓝 0) := by
      rw [← zero_add 0]
      apply Tendsto.add h_add ((const_sqnrm_A₁e₁_A₂e₂_subseq_converge_zero (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂)
   have : (fun n => Φ★ (φ n)) = (fun n => (1 / (τ * ρ)) * ‖ey★ (φ n)‖^2 + ρ * ‖A₂ (e₂★ (φ n))‖^2 + ((max (1-τ) (1-(1/τ)))*ρ) * ‖A₁ (e₁★ (φ n)) + A₂ (e₂★ (φ n))‖^2) := by
      funext n; rw [ADMM.Proof.Φ, ADMM.Proof.Ψ]
   rw [this]
   apply h_add'

include admm admm_kkt in private lemma Φ_ge :
      ∀ n , 0 ≤ (fun _ : ℕ ↦ (⨅ i, (fun n ↦ Φ★ (n + 1)) i)) n := by
   intro n
   simp only
   apply Real.iInf_nonneg (f := (fun n ↦ Φ★ (n + 1)))
   intro i
   apply (Φ_is_nonneg (admm := admm) (admm_kkt := (admm_kkt₁ (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂))) (i+1)

include admm admm_kkt in private lemma Φ_bddbelow :
      BddBelow (range (fun n ↦ Φ★ (n + 1))) := by
   simp [BddBelow , lowerBounds]
   use 0
   simp only [mem_ofPred_eq]
   intro a
   apply (Φ_is_nonneg (admm := admm) (admm_kkt := (admm_kkt₁ (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂))) (a+1)

include admm admm_kkt in private lemma Φ_le :∀ n : ℕ , (⨅ i, (fun n ↦ Φ★ (n + 1)) i) ≤ Φ★ (φ n.succ) := by
   intro n
   have := ciInf_le ((Φ_bddbelow (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂) ((φ n.succ)-1)
   have h : φ n.succ > 0:= by
      calc _
         _ ≥ n + 1  := StrictMono.id_le ((hphi_StrictMono (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂) (n + 1)
         _ > 0      :=by linarith
   have h2 : 1 ≤ φ n.succ := by linarith[h]
   have h1 : φ n.succ - 1 + 1 = φ n.succ := by apply Nat.sub_add_cancel h2
   rw[h1] at this
   exact this

include admm admm_kkt in private lemma Φ_converge_zero''' :
 Tendsto (fun _ : ℕ ↦ (⨅ i, (fun n ↦ Φ★ (n + 1)) i)) atTop (𝓝 0) := by
   apply squeeze_zero
   apply (Φ_ge (admm := admm) (admm_kkt := admm_kkt))
   apply (Φ_le (admm := admm) (admm_kkt := admm_kkt))
   have :=(Φ_subseq_converge_zero (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂
   rw[← tendsto_add_atTop_iff_nat 1] at this
   exact this

include admm admm_kkt in private lemma Φ_converge_zero'' :
 Tendsto (fun _ : ℕ ↦ (⨅ i, (fun n ↦ Φ★ (n + 1)) i)) atTop (𝓝 (⨅ i, (fun n ↦ Φ★ (n + 1)) i)) := by
 apply tendsto_const_nhds

include admm admm_kkt in private lemma Φ_converge_zero' :
      (⨅ i, (fun n ↦ Φ★ (n + 1)) i) = 0  := by
   apply tendsto_nhds_unique ((Φ_converge_zero'' (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂)
   apply (Φ_converge_zero''' (admm := admm) (admm_kkt := admm_kkt))

include admm admm_kkt in private lemma Φ_isMono :
      Antitone (fun n ↦ Φ★ (n + 1)) := by
   apply antitone_nat_of_succ_le
   intro n
   apply (Φ_is_monotone (admm := admm) (admm_kkt := (admm_kkt₁ (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂))) (n+1).toPNat'

include admm admm_kkt in private lemma Φ_converge_zero :
      Tendsto Φ★ atTop (𝓝 0) := by
   rw[← tendsto_add_atTop_iff_nat 1]
   have := tendsto_atTop_ciInf ((Φ_isMono (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂) ((Φ_bddbelow (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂)
   rwa[← (Φ_converge_zero' (admm := admm) (admm_kkt := admm_kkt))]

include admm admm_kkt in private lemma ey_le_Φ  (n : ℕ) :
      (1 / (τ * ρ)) * ‖ey★ n‖ ^ 2 ≤ Φ★ n := by
   exact (potential_component_bounds (admm := admm) (admm_kkt := (admm_kkt₁ (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂)) n).2.1

include admm admm_kkt fullrank₁ fullrank₂ in
private theorem selected_center_tendsto :
    Tendsto (fun n => (x₁ n,x₂ n,y n)) atTop (𝓝 (x₁'',x₂'',y'')) := by
  obtain ⟨K₁, _, hA₁⟩ := (A₁).toLinearMap.injective_iff_antilipschitz.mp fullrank₁
  obtain ⟨K₂, _, hA₂⟩ := (A₂).toLinearMap.injective_iff_antilipschitz.mp fullrank₂
  have hpotential := (Φ_converge_zero (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂
  have hdual := fun n => (ey_le_Φ (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂ n
  have hsecond := fun n => ineq1 (admm := admm)
    (admm_kkt := (admm_kkt₁ (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂ ) n
  have hresidual := Seq_converge_zero₁ (admm := admm)
    (admm_kkt := (admm_kkt₁ (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂ )
  have hjoint := _root_.ADMM.tendsto_of_energy_tendsto_zero A₁ A₂ hA₁ hA₂
    (α := 1 / (τ * ρ)) (β := ρ)
    (div_pos zero_lt_one (mul_pos admm.htau.1 admm.hrho)) admm.hrho
    hpotential (Eventually.of_forall hdual) (Eventually.of_forall (fun n => by
      simpa only [Real.norm_of_nonneg ((Φ_is_nonneg (admm := admm) (admm_kkt := (admm_kkt₁ (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂))) n)] using! hsecond n)) hresidual
  exact hjoint

include admm admm_kkt in private lemma e₁_converge_zero :
      Tendsto e₁★ atTop (𝓝 0) := by
  change Tendsto (fun n => x₁ n - x₁'') atTop (𝓝 0)
  exact tendsto_sub_nhds_zero_iff.mpr (selected_center_tendsto (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂).fst_nhds

include admm admm_kkt in private lemma e₂_converge_zero :
      Tendsto e₂★ atTop (𝓝 0) := by
  change Tendsto (fun n => x₂ n - x₂'') atTop (𝓝 0)
  exact tendsto_sub_nhds_zero_iff.mpr (selected_center_tendsto (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂).snd_nhds.fst_nhds

include admm admm_kkt in private lemma ey_converge_zero :
      Tendsto ey★ atTop (𝓝 0) := by
  change Tendsto (fun n => y n - y'') atTop (𝓝 0)
  exact tendsto_sub_nhds_zero_iff.mpr (selected_center_tendsto (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂).snd_nhds.snd_nhds

include admm admm_kkt in private lemma A₂e₂_le_Φ (n : ℕ) :
      ‖A₂ (e₂★ n)‖ ^ 2 ≤ (1 / ρ) * Φ★ n := by
   have h := (potential_component_bounds (admm := admm) (admm_kkt := (admm_kkt₁ (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂)) n).2.2
   have hd : ‖A₂ (e₂★ n)‖^2 ≤ Φ★ n/ρ := (le_div_iff₀ admm.hrho).mpr
     (by simpa only [mul_comm] using h)
   simpa only [one_div,div_eq_mul_inv,mul_comm,one_mul,mul_one] using hd

include admm admm_kkt in private lemma A₂e₂_le_Φ'  (n : ℕ) :
      ‖‖A₂ (e₂★ n)‖ ^ 2‖ ≤ (1 / ρ) * Φ★ n := by
  simpa only [Real.norm_of_nonneg (sq_nonneg _)] using A₂e₂_le_Φ (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂ n

include admm admm_kkt in private lemma A₂e₂_pow_converge_zero :
      Tendsto (fun n => ‖A₂ (e₂★ n)‖^2) atTop (𝓝 0) := by
  have h := ((A₂).continuous.tendsto 0).comp (e₂_converge_zero (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂)
  simpa using h.norm.pow 2

include admm admm_kkt in private lemma A₂e₂_converge_zero :
      Tendsto (fun n => ‖A₂ (e₂★ n)‖) atTop (𝓝 0) := by
  have h := ((A₂).continuous.tendsto 0).comp (e₂_converge_zero (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂)
  simpa using h.norm

include admm admm_kkt in private lemma A₁e₁_converge_zero :
      Tendsto (fun n => ‖A₁ (e₁★ n)‖) atTop (𝓝 0) := by
  have h := ((A₁).continuous.tendsto 0).comp (e₁_converge_zero (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂)
  simpa using h.norm

include admm admm_kkt in private lemma A₁e₁_converge_zero' :
      Tendsto (fun n => ‖(A₁ ∘ e₁★) n‖) atTop (𝓝 0) := by
  simpa only [Function.comp_apply] using A₁e₁_converge_zero (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂

include admm admm_kkt in private lemma CA₁e₁_converge_zero  (C : ℝ) :
      Tendsto (fun n => C * ‖A₁ (e₁★ n)‖) atTop (𝓝 0) := by
  simpa using Filter.Tendsto.const_mul C (A₁e₁_converge_zero (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂)

include admm admm_kkt in private lemma CA₂e₂_converge_zero  (C : ℝ) :
      Tendsto (fun n => C * ‖A₂ (e₂★ n)‖) atTop (𝓝 0) := by
  simpa using Filter.Tendsto.const_mul C (A₂e₂_converge_zero (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂)

include admm admm_kkt in private lemma ey_le_Φ'  (n : ℕ) :
      ‖ey★ n‖ ^ 2 ≤ (τ * ρ) * Φ★ n := by
  have h := ey_le_Φ (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂ n
  have hp : 0 < τ * ρ := mul_pos admm.htau.1 admm.hrho
  have hd : ‖ADMM.Proof.ey (admm := admm) (admm_kkt := (admm_kkt₁ (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂)) n‖ ^ 2 / (τ * ρ) ≤ ADMM.Proof.Φ (admm := admm) (admm_kkt := (admm_kkt₁ (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂)) n := by simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul, mul_one] using h
  simpa only [mul_comm] using (div_le_iff₀ hp).mp hd

include admm admm_kkt in private lemma const_φ_converge_zero :
      Tendsto (fun n => (τ * ρ) * Φ★ n) atTop (𝓝 0) := by
  simpa using Filter.Tendsto.const_mul (τ * ρ) (Φ_converge_zero (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂)

include admm admm_kkt in private lemma ey_sqnrm_converge_zero :
      Tendsto (fun n => ‖ey★ n‖^2)  atTop (𝓝 0) := by
  simpa using (ey_converge_zero (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂).norm.pow 2

include admm admm_kkt in private lemma ey_nrm_converge_zero :
      Tendsto (fun n => ‖ey★ n‖)  atTop (𝓝 0) := by
  simpa using (ey_converge_zero (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂).norm

include admm admm_kkt in private lemma x₁_converge :
      Tendsto x₁ atTop (𝓝 x₁'') := by
  exact (selected_center_tendsto (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂).fst_nhds

include admm admm_kkt in private lemma x₂_converge :
      Tendsto x₂ atTop (𝓝 x₂'') := by
  exact (selected_center_tendsto (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂).snd_nhds.fst_nhds

include admm admm_kkt in private lemma y_converge :
      Tendsto y atTop (𝓝 y'') := by
  exact (selected_center_tendsto (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂).snd_nhds.snd_nhds

include admm admm_kkt in
include fullrank₁ fullrank₂ in
private theorem ADMM_convergence :
      ∃ ( _x₁   : E₁) ( _x₂ : E₂) ( _y : F) , Convex_KKT _x₁ _x₂ _y admm
      ∧ ( Tendsto x₁ atTop (𝓝 _x₁)∧ Tendsto x₂ atTop (𝓝 _x₂)∧ Tendsto y atTop (𝓝 _y)) := by
  have h := selected_center_tendsto (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂
  exact ⟨x₁'',x₂'',y'',Iskktpair (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂,h.fst_nhds,h.snd_nhds.fst_nhds,h.snd_nhds.snd_nhds⟩

end SelectedCenter

end FiniteDimensional
end Proof
end Hilbert
end ADMM
