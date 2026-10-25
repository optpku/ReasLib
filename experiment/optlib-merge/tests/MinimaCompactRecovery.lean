import ReasLib.Topology.Semicontinuity.CompactMinimizers
noncomputable section
open Set
namespace OptlibRecovery.MinimaCompact
variable {E F : Type*} [CompleteLinearOrder F] [DenselyOrdered F]
variable [TopologicalSpace E] [TopologicalSpace F] [OrderTopology F]
variable [FirstCountableTopology E] [FirstCountableTopology F]
variable {f : E → F}

theorem IsMinOn.of_isCompact_preimage (hf : LowerSemicontinuous f) {y : F}
    (h1 : (f ⁻¹' Set.Iic y).Nonempty) (h2 : IsCompact (f ⁻¹' Set.Iic y)) :
    ∃ x, IsMinOn f univ x := by
  exact (hf.nonempty_isCompact_isMinOn_of_isCompact_sublevel h1 h2).1

theorem IsCompact_isMinOn_of_isCompact_preimage (hf : LowerSemicontinuous f) {y : F}
    (h1 : (f ⁻¹' Set.Iic y).Nonempty) (h2 : IsCompact (f ⁻¹' Set.Iic y)) :
    IsCompact {x | IsMinOn f univ x} := by
  exact (hf.nonempty_isCompact_isMinOn_of_isCompact_sublevel h1 h2).2

end OptlibRecovery.MinimaCompact
