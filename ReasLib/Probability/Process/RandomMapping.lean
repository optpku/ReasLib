module

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ReasLib.MeasureTheory.Measure.Measurability

public section

open MeasureTheory

noncomputable section

namespace ProbabilityTheory

universe u v

variable {E : Type u} {Ω : Type v}

/-- The trajectory driven by the random self-maps `R n` starts at `x` and at each step
applies the corresponding map with the same sample. In particular,
`X⁽ˣ⁾_0 = x` and `X⁽ˣ⁾_{n+1} = R_n (X⁽ˣ⁾_n)`. -/
@[expose] def stochasticMatrixTrajectory (R : ℕ → Ω → E → E) (x : E) : ℕ → Ω → E
  | 0 => fun _ ↦ x
  | n + 1 => fun ω ↦ R n ω (stochasticMatrixTrajectory R x n ω)

/-- The chain driven by the random maps `R` starts from the deterministic initial state `x`. -/
theorem stochasticMatrixTrajectory_zero (R : ℕ → Ω → E → E) (x : E) :
    stochasticMatrixTrajectory R x 0 = fun _ ↦ x := rfl

/-- The trajectory at time `n + 1` is obtained by applying `R n` to the state at time `n`
at the same sample. -/
theorem stochasticMatrixTrajectory_succ (R : ℕ → Ω → E → E) (x : E) (n : ℕ) :
    stochasticMatrixTrajectory R x (n + 1) =
      fun ω ↦ R n ω (stochasticMatrixTrajectory R x n ω) := rfl

variable [MeasurableSpace Ω] [MeasurableSpace E]

/-- The path law `Pₓ = 𝓛[X⁽ˣ⁾]` of the random-mapping chain started at `x` is the pushforward
of `P` along the trajectory map, provided that map is almost everywhere measurable under `P`. -/
@[expose] def randomMappingPathLaw (P : ProbabilityMeasure Ω) (R : ℕ → Ω → E → E) (x : E)
    (h_path :
      AEMeasurable (fun ω ↦ fun n ↦ stochasticMatrixTrajectory R x n ω) (P : Measure Ω)) :
    ProbabilityMeasure (ℕ → E) :=
  P.mapAEMeasurable h_path

/-- The underlying measure of the random-mapping path law is the pushforward of `P` by
the trajectory map `ω ↦ (n ↦ stochasticMatrixTrajectory R x n ω)`. -/
theorem randomMappingPathLaw_toMeasure (P : ProbabilityMeasure Ω) (R : ℕ → Ω → E → E) (x : E)
    (h_path :
      AEMeasurable (fun ω ↦ fun n ↦ stochasticMatrixTrajectory R x n ω) (P : Measure Ω)) :
    (randomMappingPathLaw P R x h_path : Measure (ℕ → E)) =
      (P : Measure Ω).map (fun ω ↦ fun n ↦ stochasticMatrixTrajectory R x n ω) := rfl

end ProbabilityTheory
