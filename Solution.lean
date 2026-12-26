module

public import Wavelets

/-! # The two connectivity theorems -/

@[expose] public section
noncomputable section
namespace Wavelets

open MeasureTheory Set
open scoped ENNReal

/-- Theorem 1. Deform to an MSF wavelet, then connect within the MSF class. -/
theorem connectivity : IsPathConnected W := by
  obtain ⟨ψ,hψ⟩ := msf_nonempty
  refine ⟨ψ,msf_subset hψ,?_⟩
  intro φ hφ
  obtain ⟨χ,hχ,p⟩ := deformation hφ
  exact ((msf_join hψ hχ).mono msf_subset).trans (p.symm.mono fun _ h => h.1)

/-- Theorem 2. Use the fixed-dimension bridge between the two MSF endpoints. -/
theorem fixed_dimension_connectivity (d : ℝ → ℝ≥0∞) (hd : (Wd d).Nonempty) :
    IsPathConnected (Wd d) := by
  obtain ⟨ψ,hψ⟩ := hd
  refine ⟨ψ,hψ,?_⟩
  intro φ hφ
  obtain ⟨χ,hχ,p⟩ := deformation hψ.1
  obtain ⟨η,hη,q⟩ := deformation hφ.1
  have p' : JoinedIn (Wd d) ψ χ := p.mono fun _ h => ⟨h.1,h.2.trans hψ.2⟩
  have q' : JoinedIn (Wd d) φ η := q.mono fun _ h => ⟨h.1,h.2.trans hφ.2⟩
  have b := msf_fixed_join hχ hη p'.target_mem.2 q'.target_mem.2
  exact (p'.trans (b.mono inter_subset_right)).trans q'.symm

end Wavelets
