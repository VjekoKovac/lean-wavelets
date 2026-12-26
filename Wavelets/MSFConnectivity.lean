module

public import Wavelets.Bridge
public import Wavelets.ExchangeBridge
public import Wavelets.Reduction

/-! # Connectivity within the minimally supported frequency class -/
@[expose] public section
noncomputable section
namespace Wavelets

open MeasureTheory Set Filter Topology
open scoped FourierTransform unitInterval ENNReal

theorem msf_fixed_join {ψ φ : H} (hψ : ψ ∈ MSF) (hφ : φ ∈ MSF)
    {d : ℝ → ℝ≥0∞} (he : dimension ψ =ᵐ[volume] d) (he' : dimension φ =ᵐ[volume] d) :
    JoinedIn (MSFd d) ψ φ := by
  obtain ⟨E,hE,hψ⟩ := hψ
  obtain ⟨F,hF,hφ⟩ := hφ
  have hd := (dimension_of_modulus hψ).symm.trans he
  have hd' := he'.symm.trans (dimension_of_modulus hφ)
  obtain ⟨p,h₀,h₁,hs,hc⟩ := Exchange.fixed_bridge hE hF (hd.trans hd')
  exact (joined_over_tiles (p := p) (ψ := ψ) (φ := φ) ⟨fun t => (hs t).1,hc⟩
    (h₀.symm ▸ hψ) (h₁.symm ▸ hφ)).2 _ fun t => (hs t).2.trans hd

theorem msf_join {ψ φ : H} (hψ : ψ ∈ MSF) (hφ : φ ∈ MSF) : JoinedIn MSF ψ φ := by
  obtain ⟨E,hE,hψ⟩ := hψ
  obtain ⟨F,hF,hφ⟩ := hφ
  obtain ⟨p,h₀,hs,hc,hd⟩ := Exchange.reduce_bridge hE hF
  obtain ⟨χ,hχ⟩ := tile_realized (hs 1)
  have h₁ := (joined_over_tiles (p := p) (ψ := ψ) (φ := χ) ⟨hs,hc⟩ (h₀.symm ▸ hψ) hχ).1
  have h₂ := msf_fixed_join (ψ := χ) (φ := φ) ⟨_,hs 1,hχ⟩ ⟨F,hF,hφ⟩
    ((dimension_of_modulus hχ).trans hd) (dimension_of_modulus hφ)
  exact h₁.trans (h₂.mono inter_subset_left)

theorem msf_connected : IsPathConnected MSF := by
  obtain ⟨ψ,hψ⟩ := msf_nonempty
  exact ⟨ψ,hψ, fun _ => msf_join hψ⟩

theorem msf_fixed_connected (d : ℝ → ℝ≥0∞) (h : (MSFd d).Nonempty) :
    IsPathConnected (MSFd d) := by
  obtain ⟨ψ,hψ⟩ := h
  exact ⟨ψ,hψ, fun _ hφ => msf_fixed_join hψ.1 hφ.1 hψ.2.2 hφ.2.2⟩

end Wavelets
