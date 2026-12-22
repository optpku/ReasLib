/-
Source: https://github.com/openai/math
-/

/-
Adapted from openai/math at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0).
The numeral proofs, multi-indices and transition data come from lean/OAI/Analysis/PeriodicLattice/Basic.lean and the following
files under lean/OAI/MathematicalPhysics/
* AlternatingFlow/Model.lean and RapidForcing/Model.lean
* NavierStokes/Material/{Model,Machines}.lean and NavierStokes/ShearFlows/Model.lean
* NavierStokes/VelocityDetection/{Model,Cylinder}.lean
* NavierStokes/ForcedComputation/Detector/DetectorProcessorSupport.lean

The computability proof comes from NavierStokes/BalancedTransport/ComputabilityRules.lean
and RapidForcing/RawMachine.lean under the same directory.
-/
module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Computability.Partrec

/-!
# Numerals and finite indices in the flow models

The models use the bounds on small numerals as local instances for coordinates and
coefficients. The machine programs also read the natural number stored in a finite index.
-/

public section

/-- Orders of the three spatial partial derivatives. -/
abbrev OAI.MultiIndex := Fin 3 → ℕ

/-- Total order of a spatial derivative. -/
@[expose] def OAI.MultiIndex.order (α : OAI.MultiIndex) : ℕ := ∑ i, α i

/-- Next state, symbol to write and one of three head movements. -/
abbrev OAI.TapeInstruction := ℕ × ℕ × Fin 3

namespace OAI.Numerals

theorem neZeroTwo : NeZero 2 := ⟨Nat.succ_ne_zero 1⟩

theorem neZeroThree : NeZero 3 := ⟨Nat.succ_ne_zero 2⟩

theorem twoAtLeastTwo : Nat.AtLeastTwo 2 := ⟨Nat.le_refl 2⟩

theorem threeAtLeastTwo : Nat.AtLeastTwo 3 := ⟨Nat.le_succ 2⟩

theorem fourAtLeastTwo : Nat.AtLeastTwo 4 := ⟨by decide⟩

theorem eightAtLeastTwo : Nat.AtLeastTwo 8 := ⟨by decide⟩

end OAI.Numerals

/-- Reading the natural number represented by a finite index is computable. -/
theorem Computable.fin_val {n : ℕ} : Computable (fun i : Fin n => i.val) :=
  Primrec.fin_val.to_comp
