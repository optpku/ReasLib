/-
Source: https://github.com/openai/math
-/

/- Adapted from openai/math, lean/OAI/Analysis/PeriodicLattice/RationalArithmetic.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
import ReasLib.Analysis.FluidMechanics.NavierStokes.Support.Analysis.PeriodicLattice.FieldCertificates
import ReasLib.Computability.Primrec.FunProp

namespace OAI

/-! Uniform lattice constants and rational sums. -/

namespace PeriodicLattice

attribute [local instance] OAI.PeriodicLattice.finiteFunctionEncodingBasic

noncomputable section

namespace RecursiveArithmetic

theorem program_of_computable {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → β} (hf : Computable f) :
    ∃ P : Program, ∀ a, Encodable.encode (f a) ∈ P.eval (Encodable.encode a) := by
  obtain ⟨P,hP⟩ := Nat.Partrec.Code.exists_code.mp hf
  refine ⟨P,fun a => ?_⟩
  rw [hP]
  simp
end RecursiveArithmetic

namespace Quantitative

noncomputable def latticeConstants (ν : ℝ) (N : ℕ) (hν : ‖ν‖ ≤ N)
    (d : Input) (r : ℕ) (α : MultiIndex) (J : ℕ) : ℕ :=
  velocityCertificate.mixedBudget d r α J + (forceCertificate ν N hν).mixedBudget d r α J +
    (solenoidalForceCertificate ν N hν).mixedBudget d r α J

theorem latticeConstants_effective (ν : ℝ) (N : ℕ) (hν : ‖ν‖ ≤ N) :
    EffectiveConstants (latticeConstants ν N hν) := by
  have hc : Primrec (fun p : Input × ℕ × MultiIndex × ℕ =>
      latticeConstants ν N hν p.1 p.2.1 p.2.2.1 p.2.2.2) :=
    Primrec.nat_add.comp (Primrec.nat_add.comp velocityCertificate.mixedBudget_recursive
      (forceCertificate ν N hν).mixedBudget_recursive) (solenoidalForceCertificate ν N hν).mixedBudget_recursive
  obtain ⟨P,hP⟩ := RecursiveArithmetic.program_of_computable hc.to_comp
  exact ⟨P,fun d _ r α J => hP (d,r,α,J)⟩

theorem latticeConstants_bounds (ν : ℝ) (N : ℕ) (hν : ‖ν‖ ≤ N) (d : Input) (hd : d.WellFormed) :
    RapidPair (FluidLift.velocity d) (FluidLift.force ν d) (latticeConstants ν N hν d) ∧
    RapidPair (FluidLift.velocity d) (FluidLift.solenoidalForce ν d) (latticeConstants ν N hν d) := by
  have hpair {F G : Input → VectorField} (hf : FieldCertificate F) (hg : FieldCertificate G)
      {C : ℕ → MultiIndex → ℕ → ℕ}
      (hc : ∀ r α J, hf.mixedBudget d r α J + hg.mixedBudget d r α J ≤ C r α J) : RapidPair (F d) (G d) C := by
    intro r J α t ht
    calc
      _ ≤ (hf.mixedBudget d r α J : ℝ) / (1+t)^J + (hg.mixedBudget d r α J : ℝ) / (1+t)^J :=
        add_le_add (hf.sup_estimate d hd r α J ht) (hg.sup_estimate d hd r α J ht)
      _ = ((hf.mixedBudget d r α J + hg.mixedBudget d r α J : ℕ) : ℝ) / (1+t)^J := by rw [Nat.cast_add, add_div]
      _ ≤ _ := div_le_div_of_nonneg_right (Nat.cast_le.mpr (hc r α J)) (by positivity)
  constructor
  · exact hpair velocityCertificate (forceCertificate ν N hν) (fun r α J => Nat.le_add_right _ _)
  · apply hpair velocityCertificate (solenoidalForceCertificate ν N hν)
    intro r α J
    exact Nat.add_le_add_right (Nat.le_add_right _ _) _
end Quantitative

namespace RecursiveArithmetic
open Encodable Primrec

open scoped Rat.ReducedPair

@[fun_prop] theorem listSumRat : Primrec (List.sum : List ℚ → ℚ) := by
  exact (Primrec.list_foldr Primrec.id (Primrec.const 0)
    (Primrec.rat_add_pair.comp ((Primrec.fst.comp Primrec.snd).pair (Primrec.snd.comp Primrec.snd))).to₂).of_eq
    (fun l => by dsimp only; induction l <;> simp_all)

@[fun_prop] theorem sumRangeRat {α : Type*} [Primcodable α] {f : α → ℕ} {g : α → ℕ → ℚ}
    (hf : Primrec f) (hg : Primrec₂ g) : Primrec (fun a => ∑ i ∈ Finset.range (f a), g a i) :=
  (Primrec.rat_sum_range hg).comp Primrec.id hf

end RecursiveArithmetic

end
end PeriodicLattice

end OAI
