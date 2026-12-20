/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Analysis.Matrix.MeasurableSpace

/-! # Product volume and Borel structures on matrices -/

@[expose] public noncomputable section

open MeasureTheory

variable {m n R : Type*}

section

variable [Countable m] [Countable n] [TopologicalSpace R]

variable [Finite m] [Finite n] [Countable R] [LocallyCompactSpace R] in
deriving instance Countable, LocallyCompactSpace for Matrix m n R

variable [PolishSpace R]

deriving instance PolishSpace for Matrix m n R

end

instance [Fintype m] [Fintype n] [MeasureSpace R] : MeasureSpace (Matrix m n R) where
  toMeasurableSpace := inferInstanceAs (MeasurableSpace (Matrix m n R))
  volume := (volume : Measure (m → n → R))

variable {A : Type*} [Fintype n] [Fintype m] [MeasureSpace A]

instance [SigmaFinite (@volume A _)] : SigmaFinite (@volume (Matrix m n A) _) :=
  Measure.pi.sigmaFinite _

variable [AddGroup A] [TopologicalSpace A]
  [(@volume A _).IsAddHaarMeasure] [SigmaFinite (@volume A _)] [MeasurableAdd A]

instance : (@volume (Matrix m n A) _).IsAddHaarMeasure :=
  inferInstanceAs (@volume (m → n → A) _).IsAddHaarMeasure

end
