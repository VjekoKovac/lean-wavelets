module

public import Wavelets.FromTiles
public import Wavelets.Shannon
public import Wavelets.Phase
public import Wavelets.ExchangePath

/-! # Lifting wavelet-set paths and joining their endpoints
Unimodular phases are unrestricted on the tiles. The estimate in the paper
is preserved by the inverse Plancherel isometry.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology FourierTransform
open scoped unitInterval FourierTransform symmDiff ENNReal

namespace Wavelets

def MSF : Set H := {ψ | ∃ E, Exchange.IsWaveletSet E ∧ HasModulus (𝓕 ψ) E}

def MSFd (d : ℝ → ℝ≥0∞) := MSF ∩ Wd d

theorem msf_subset : MSF ⊆ W := by
  rintro ψ ⟨_,hE,hψ⟩
  exact wavelet_of_tile hE hψ

theorem tile_realized {E : Set ℝ} (hE : Exchange.IsWaveletSet E) :
    ∃ ψ : H, HasModulus (𝓕 ψ) E := by
  have h := memLp_indicator_const (μ := volume) 2 hE.measurable.nullMeasurableSet
    (1 : ℂ) (Or.inr (show volume E ≠ ∞ by simp [volume_eq_one hE]))
  refine ⟨𝓕⁻ (h.toLp _ : H), ?_⟩
  rw [fourier_fourierInv_eq]
  filter_upwards [h.coeFn_toLp] with x hx
  by_cases hx' : x ∈ E <;> simp [hx, hx']

theorem msf_nonempty : MSF.Nonempty := by
  obtain ⟨ψ,hψ⟩ := tile_realized shannon_isWaveletSet
  exact ⟨ψ, shannon, shannon_isWaveletSet, hψ⟩

theorem wavelets_nonempty : W.Nonempty := msf_nonempty.mono msf_subset

def SetPath (p : I → Set ℝ) : Prop :=
  (∀ t, Exchange.IsWaveletSet (p t)) ∧
  ∀ s, Tendsto (fun t => volume (p t ∆ p s)) (𝓝 s) (𝓝 0)

/-- The quantitative MSF bridge, including the a.e. dimension formula along the path. -/
theorem lift_tiles {p : I → Set ℝ} (hp : SetPath p) {ψ φ : H}
    (hψ : HasModulus (𝓕 ψ) (p 0)) (hφ : HasModulus (𝓕 φ) (p 1)) :
    ∃ γ : Path ψ φ, (∀ t, γ t ∈ W ∧ HasModulus (𝓕 (γ t)) (p t) ∧
        dimension (γ t) =ᵐ[volume] Exchange.dimension (p t)) ∧
      ∀ t s, ‖γ t - γ s‖ ^ 2 ≤
        (volume (p t ∆ p s)).toReal + Real.pi ^ 2 * ((t : ℝ) - s) ^ 2 := by
  obtain ⟨q,hq,hb⟩ := phase_lift_estimate (fun t => (hp.1 t).measurable)
    (fun t => volume_eq_one (hp.1 t)) hp.2 hψ hφ
  let U := (Lp.fourierTransformₗᵢ ℝ ℂ).symm
  let γ : Path ψ φ := (q.map U.continuous).cast
    ((Lp.fourierTransformₗᵢ ℝ ℂ).symm_apply_apply ψ).symm
    ((Lp.fourierTransformₗᵢ ℝ ℂ).symm_apply_apply φ).symm
  refine ⟨γ, ?_, ?_⟩
  · intro t
    have hm : HasModulus (𝓕 (γ t)) (p t) := by
      change HasModulus (𝓕 (𝓕⁻ (q t) : H)) (p t)
      rw [fourier_fourierInv_eq]
      exact hq t
    exact ⟨wavelet_of_tile (hp.1 t) hm, hm, dimension_of_modulus hm⟩
  · intro t s
    change ‖U (q t) - U (q s)‖ ^ 2 ≤ _
    rw [← map_sub, U.norm_map]
    exact hb t s

theorem joined_over_tiles {p : I → Set ℝ} (hp : SetPath p) {ψ φ : H}
    (hψ : HasModulus (𝓕 ψ) (p 0)) (hφ : HasModulus (𝓕 φ) (p 1)) :
    JoinedIn MSF ψ φ ∧ ∀ d : ℝ → ℝ≥0∞, (∀ t, Exchange.dimension (p t) =ᵐ[volume] d) →
      JoinedIn (MSFd d) ψ φ := by
  obtain ⟨γ,hγ,_⟩ := lift_tiles hp hψ hφ
  have hm (t : I) : γ t ∈ MSF := ⟨p t, hp.1 t, (hγ t).2.1⟩
  exact ⟨⟨γ,hm⟩, fun d hd => ⟨γ,fun t =>
    ⟨hm t, (hγ t).1, (hγ t).2.2.trans (hd t)⟩⟩⟩

/-- All phases on a fixed tile are path connected, within its dimension class. -/
theorem fixed_tile {E : Set ℝ} (hE : Exchange.IsWaveletSet E) :
    IsPathConnected {ψ : H | HasModulus (𝓕 ψ) E} := by
  obtain ⟨ψ,hψ⟩ := tile_realized hE
  refine ⟨ψ,hψ,fun φ hφ => ?_⟩
  have hp : SetPath (fun _ => E) := ⟨fun _ => hE, fun s => by simp⟩
  obtain ⟨γ,hγ,_⟩ := lift_tiles (ψ := ψ) (φ := φ) hp hψ hφ
  exact ⟨γ, fun t => (hγ t).2.1⟩

/-- One complete exchange of a matched layer, with arbitrary endpoint phases. -/
theorem joined_exchange {E T A : Set ℝ} {L : ℕ}
    (hE : Exchange.IsWaveletSet E) (hT : MeasurableSet T) (ht : T ⊆ E)
    (ha : Exchange.scale L A ⊆ E) (hd : Disjoint T (Exchange.scale L A))
    {τ : ℝ → ℝ} (hτm : Measurable τ) (hτ : BijOn τ T A)
    (hshift : ∀ t ∈ T, ∃ k : ℤ, τ t = t + (k : ℝ)) {ψ φ : H}
    (hψ : HasModulus (𝓕 ψ) E) (hφ : HasModulus (𝓕 φ) (Exchange.exchange E T A L)) :
    JoinedIn (MSFd (dimension ψ)) ψ φ := by
  obtain ⟨p,h₀,h₁,hs,hc,_⟩ := Exchange.exchange_path hE hT ht ha hd hτm hτ hshift
  exact (joined_over_tiles (p := p) (ψ := ψ) (φ := φ) ⟨fun t => (hs t).1,hc⟩
    (h₀.symm ▸ hψ) (h₁.symm ▸ hφ)).2 _ fun t =>
      (hs t).2.trans (dimension_of_modulus hψ).symm

end Wavelets
