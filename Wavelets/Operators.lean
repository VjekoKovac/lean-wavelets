module

public import Wavelets.CoreDefs

/-! # Dilation, integer modulation and the basis criterion -/

@[expose] public section
noncomputable section
namespace Wavelets

open MeasureTheory Submodule Filter Set FourierTransform
open scoped FourierTransform InnerProductSpace ENNReal

theorem mem_W_iff (ψ : H) : ψ ∈ W ↔ BasisFor (𝓕 ψ) := by
  let U := Lp.fourierTransformₗᵢ ℝ ℂ
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨HilbertBasis.ofRepr (U.symm.trans b.repr), ?_⟩
    funext ⟨j,k⟩
    have h : b (j,k) = atom j k ψ := Lp.ext (EventuallyEq.trans (hb j k) (atom_apply j k ψ).symm)
    change 𝓕 (b (j,k)) = _
    rw [h]
    exact fourier_atom _ _ _
  · rintro ⟨b,hb⟩
    refine ⟨HilbertBasis.ofRepr (U.trans b.repr), fun j k => ?_⟩
    have h : U.symm (b (j,k)) = atom j k ψ := by
      apply U.injective
      rw [U.apply_symm_apply, hb]
      exact (fourier_atom _ _ _).symm
    change ∀ᵐ x ∂volume, U.symm (b (j,k)) x = _
    rw [h]
    exact atom_apply _ _ _

theorem norm_modulate (l : ℤ) (g : H) : ‖modulate l g‖ = ‖g‖ := by
  have he : ∀ᵐ x ∂volume, ‖modulate l g x‖ = ‖g x‖ := by
    filter_upwards [modulate_apply l g] with x h
    rw [h, norm_mul, norm_character, one_mul]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (he.mono fun _ h => h.le))
    (Lp.norm_le_norm_of_ae_le (he.mono fun _ h => h.ge))

def M (l : ℤ) : H →ₗᵢ[ℂ] H where
  toFun := modulate l
  map_add' f g := by
    refine Lp.ext ?_
    filter_upwards [modulate_apply l (f+g), Lp.coeFn_add (modulate l f) (modulate l g),
      modulate_apply l f, modulate_apply l g, Lp.coeFn_add f g] with x h₁ h₂ h₃ h₄ h₅
    simp only [Pi.add_apply] at *
    rw [h₁, h₂, h₃, h₄, h₅, mul_add]
  map_smul' c f := by
    refine Lp.ext ?_
    filter_upwards [modulate_apply l (c • f), Lp.coeFn_smul c (modulate l f),
      modulate_apply l f, Lp.coeFn_smul c f] with x h₁ h₂ h₃ h₄
    simp only [Pi.smul_apply, RingHom.id_apply] at *
    rw [h₁, h₂, h₃, h₄, smul_eq_mul, smul_eq_mul, mul_left_comm]
  norm_map' := norm_modulate l

theorem M_apply (l : ℤ) (g : H) : M l g = modulate l g := rfl

@[simp] theorem M_zero (g : H) : M 0 g = g := by
  refine Lp.ext ?_
  rw [M_apply]
  filter_upwards [modulate_apply 0 g] with x h
  simp [h, character]

theorem M_add (l k : ℤ) (g : H) : M (l+k) g = M l (M k g) := by
  apply Lp.ext
  simp only [M_apply]
  filter_upwards [modulate_apply (l+k) g, modulate_apply l (modulate k g), modulate_apply k g]
    with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, character, neg_add, fourier_add, mul_assoc]
  rfl

theorem adj_M (l : ℤ) (g h : H) : ⟪M l g, h⟫_ℂ = ⟪g, M (-l) h⟫_ℂ := by
  rw [← (M l).inner_map_map g, ← M_add, add_neg_cancel, M_zero]

theorem character_period (l k : ℤ) (x : ℝ) :
    character l (x+k) = character l x := by
  have he : ((k:ℝ) : UnitAddCircle) = 0 := by
    rw [show (k : ℝ) = k • (1:ℝ) by simp, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
  rw [character, AddCircle.coe_add, he, add_zero, character]

@[simp] theorem D_zero (g : H) : D 0 g = g := by
  refine Lp.ext ?_
  filter_upwards [D_apply 0 g] with x h
  simp [h]

theorem D_add (l j : ℤ) (g : H) : D (l+j) g = D l (D j g) := by
  apply Lp.ext
  filter_upwards [D_apply (l+j) g, D_apply l (D j g),
    (qmp (show (2:ℝ)^(-l) ≠ 0 by positivity)).ae (D_apply j g)] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, neg_add, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), Real.sqrt_mul (by positivity),
    smul_smul, mul_assoc, mul_left_comm ((2:ℝ)^(-l))]

theorem adj_D (l : ℤ) (g h : H) : ⟪D l g, h⟫_ℂ = ⟪g, D (-l) h⟫_ℂ := by
  rw [← (D l).inner_map_map g, ← D_add, add_neg_cancel, D_zero]

theorem M_D_nat (l : ℤ) (j : ℕ) (g : H) :
    M l (D (j:ℤ) g) = D j (M ((2:ℤ)^j*l) g) := by
  apply Lp.ext
  simp only [M_apply]
  filter_upwards [modulate_apply l (D j g), D_apply j g,
    D_apply j (modulate ((2:ℤ)^j*l) g), (qmp (show (2:ℝ)^(-(j:ℤ)) ≠ 0 by positivity)).ae
      (modulate_apply ((2:ℤ)^j*l) g)] with x h₁ h₂ h₃ h₄
  have he : character ((2:ℤ)^j*l) (2^(-(j:ℤ))*x) = character l x := by
    rw [character, character, fourier_coe_apply, fourier_coe_apply, zpow_neg, zpow_natCast]
    push_cast
    congr 1
    field_simp
  rw [h₁, h₂, h₃, h₄, he, mul_smul_comm]

theorem system_eq (f : H) (j k : ℤ) : system f (j,k) = D j (M k f) := rfl

theorem M_system (l : ℤ) (j : ℕ) (k : ℤ) (f : H) :
    M l (system f (j,k)) = system f (j,2^j*l+k) := by
  rw [system_eq, M_D_nat, ← M_add, system_eq]

end Wavelets
