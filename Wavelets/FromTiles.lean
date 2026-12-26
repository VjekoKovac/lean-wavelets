module

public import Wavelets.Covariance
public import Wavelets.MSF

/-! # From simultaneous tiles to complex dyadic orthonormal bases -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped FourierTransform InnerProductSpace ENNReal

namespace Wavelets

variable {E : Set ℝ} {ψ : H}

/-- A.e. equality of moduli survives all countably many affine substitutions
in the dimension function. This also handles the choice of L² representatives. -/
theorem dimSum_congr {f g : ℝ → ℝ≥0∞} (h : f =ᵐ[volume] g) :
    Exchange.dimSum f =ᵐ[volume] Exchange.dimSum g := by
  have hc (j : ℕ) (k : ℤ) : ∀ᵐ x ∂volume,
      f ((2:ℝ)^(j+1) * (x+k)) = g ((2:ℝ)^(j+1) * (x+k)) :=
    (measurePreserving_add_right volume (k : ℝ)).quasiMeasurePreserving.ae
      ((qmp (show (2:ℝ)^(j+1) ≠ 0 by positivity)).ae h)
  filter_upwards [ae_all_iff.mpr (fun j => ae_all_iff.mpr (hc j))] with x hx
  exact tsum_congr fun j => tsum_congr (hx j)

theorem dimension_of_modulus (hf : HasModulus (𝓕 ψ) E) :
    dimension ψ =ᵐ[volume] Exchange.dimension E := by
  apply dimSum_congr (f := fun x => ENNReal.ofReal (‖(𝓕 ψ : H) x‖ ^ 2))
  filter_upwards [hf] with x hx
  by_cases h : x ∈ E <;> simp [hx, Exchange.ind, h]

/-- At scale j, the transformed atom vanishes off the j-th dyadic copy. -/
theorem atom_supported (hf : HasModulus (𝓕 ψ) E) (j k : ℤ) :
    ∀ᵐ x ∂volume, (2:ℝ)^(-j) * x ∉ E → (𝓕 (atom j k ψ) : H) x = 0 := by
  have ha : 0 < (2:ℝ)^(-j) := by positivity
  rw [fourier_atom]
  filter_upwards [stretch_apply ha (modulate k (𝓕 ψ)), (qmp ha.ne').ae (modulate_apply k (𝓕 ψ)),
    (qmp ha.ne').ae hf] with x h₁ h₂ h₃
  intro hx
  rw [indicator_of_notMem hx, norm_eq_zero] at h₃
  rw [h₁, h₂, h₃, mul_zero, smul_zero]

theorem atom_orthonormal (hE : Exchange.IsWaveletSet E) (hf : HasModulus (𝓕 ψ) E) :
    Orthonormal ℂ (fun i : ℤ × ℤ => atom i.1 i.2 ψ) := by
  rw [orthonormal_iff_ite]
  rintro ⟨i,k⟩ ⟨j,l⟩
  change ⟪atom i k ψ, atom j l ψ⟫_ℂ = _
  rw [← Lp.inner_fourier_eq]
  by_cases h : i = j
  · subst j
    have hu := (msf_one_scale hE hf (fun n => modulate n (𝓕 ψ))
      (fun n => modulate_apply n (𝓕 ψ))).1
    rw [fourier_atom, fourier_atom, LinearIsometry.inner_map_map]
    simpa using orthonormal_iff_ite.mp hu k l
  · rw [ite_eq_right (by simp [h]), L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [atom_supported hf i k, atom_supported hf j l, hE.dilates] with x hi hj hx
    by_cases hix : (2:ℝ)^(-i) * x ∈ E
    · have hnot : (2:ℝ)^(-j) * x ∉ E := fun hjx => h (neg_injective
        ((unique_hit_of_sum_eq_one (fun n => (2:ℝ)^n*x) hx).unique hix hjx))
      rw [hj hnot, inner_zero_right, Pi.zero_apply]
    · rw [hi hix, inner_zero_left, Pi.zero_apply]

/-- A function orthogonal to the whole affine system vanishes. -/
theorem atom_total (hE : Exchange.IsWaveletSet E) (hf : HasModulus (𝓕 ψ) E)
    (g : H) (hg : ∀ j k, ⟪atom j k ψ, g⟫_ℂ = 0) : g = 0 := by
  have hu := (msf_one_scale hE hf (fun n => modulate n (𝓕 ψ))
    (fun n => modulate_apply n (𝓕 ψ))).2
  have hv (j : ℤ) : ∀ᵐ x ∂volume, (2:ℝ)^(-j) * x ∈ E → (𝓕 g : H) x = 0 := by
    have ha : 0 < (2:ℝ)^(-j) := by positivity
    have hb : 0 < (2:ℝ)^j := by positivity
    let v := stretch hb (𝓕 g)
    have hcan : stretch ha v = 𝓕 g :=
      stretch_cancel ha hb (by rw [zpow_neg, mul_inv_cancel₀ hb.ne']) _
    have horth (k : ℤ) : ⟪modulate k (𝓕 ψ), v⟫_ℂ = 0 := by
      rw [← (stretch ha).inner_map_map, hcan, ← fourier_atom, Lp.inner_fourier_eq, hg]
    filter_upwards [(qmp ha.ne').ae (hu v horth), stretch_apply ha v] with x hx hvx
    intro he
    rw [← hcan, hvx, hx he, smul_zero]
  have hz : (𝓕 g : H) = 0 := by
    apply Lp.ext
    filter_upwards [ae_all_iff.mpr hv, hE.dilates, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)]
      with x hx htil hz
    obtain ⟨j,hj⟩ := (unique_hit_of_sum_eq_one (fun n => (2:ℝ)^n*x) htil).exists
    rw [hz, hx (-j) (by simpa using hj)]
    rfl
  exact (Lp.fourierTransformₗᵢ ℝ ℂ).injective (hz.trans (map_zero _).symm)

/-- The sufficient direction of the MSF characterization, including completeness
of the time-domain system and unrestricted complex phases. -/
theorem wavelet_of_tile (hE : Exchange.IsWaveletSet E) (hf : HasModulus (𝓕 ψ) E) : ψ ∈ W := by
  let v : ℤ × ℤ → H := fun i => atom i.1 i.2 ψ
  have ho : Orthonormal ℂ v := atom_orthonormal hE hf
  have hs : (Submodule.span ℂ (range v))ᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro g hg
    change g = 0
    exact atom_total hE hf g fun j k =>
      (Submodule.mem_orthogonal _ _).mp hg (v (j,k))
        (Submodule.subset_span (mem_range_self (j,k)))
  refine ⟨HilbertBasis.mkOfOrthogonalEqBot ho hs, fun j k => ?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact atom_apply j k ψ

end Wavelets
