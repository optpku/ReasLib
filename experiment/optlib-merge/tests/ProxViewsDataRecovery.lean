import ReasLib.Optimization.Proximal.Real.Basic
noncomputable section
open Set
namespace OptlibRecovery.ProxViews
variable {E : Type*} [NormedAddCommGroup E]
def prox_prop (f : E → ℝ) (x : E) (xm : E) : Prop :=
  IsMinOn (fun u ↦ f u + ‖u - x‖ ^ 2 / 2) univ xm

def prox_set (f : E → ℝ) (x : E) : Set E := {u | prox_prop f x u}

theorem prox_prop_iff (f:E→ℝ) (x u:E) : prox_prop f x u ↔u∈prox[f.toEReal] x :=
  (mem_prox_toEReal_iff f x u).symm

theorem prox_set_eq (f:E→ℝ) (x:E) : prox_set f x=prox[f.toEReal] x :=
  Set.ext fun u => prox_prop_iff f x u
end OptlibRecovery.ProxViews
