import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_2
import ReasLib.Optimization.Proximal.Operators.SoftThresholding

noncomputable section

universe u v

section

variable {ι : Type u}
variable {α : Type v} [Ring α] [LinearOrder α]

@[inherit_doc] scoped[SoftThreshold] notation "T_[" l "]" => softThreshold l

open scoped SoftThreshold

/- Definition 6.3: soft thresholding on coordinate products is the coordinatewise lift of
scalar soft thresholding. -/
#check (softThreshold :
  α → PiLp 2 (fun _ : ι => α) → PiLp 2 (fun _ : ι => α))

#check (softThreshold_apply :
  ∀ (lam : α) (x : PiLp 2 (fun _ : ι => α)) (i : ι),
    T_[lam] x i = 𝒯[lam] (x i))

end
