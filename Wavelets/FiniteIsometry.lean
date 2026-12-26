module

public import Wavelets.Definitions
public import Wavelets.FiniteSinc

/-!
# Fiberization as a unitary map

The frequency-side identification used in Sections 2 and 4 of *Wavelets
Connectivity Problem*. The base is the half-open interval of length one
centered at zero. Decomposing Lebesgue measure over all translates proves
both surjectivity and isometry without choosing representatives on the
boundary of a quotient.
-/

@[expose] public section

noncomputable section
namespace Wavelets.Fiber

open Filter Topology MeasureTheory
open scoped ENNReal NNReal lp InnerProductSpace

abbrev cell := Set.Ico (-(1 / 2 : ℝ)) (1 / 2)
abbrev base := (volume : Measure ℝ).restrict cell
abbrev Sections := Lp H 2 base

/-- Almost every base point gives strictly decreasing weights in its order. -/
theorem regular_ae : ∀ᵐ ξ ∂base, Regular ξ := by
  have hne (x : ℝ) : ∀ᵐ y ∂volume, y ≠ x := by simp [ae_iff]
  filter_upwards [ae_restrict_mem (μ := volume) (show MeasurableSet cell from measurableSet_Ico),
    ae_restrict_of_ae (hne (0 : ℝ)),
    ae_restrict_of_ae (hne (-(1 / 2) : ℝ))] with ξ h he hn
  exact ⟨abs_pos.mpr he, abs_lt.mpr ⟨lt_of_le_of_ne h.1 hn.symm, h.2⟩⟩

/-- Evaluation of a strongly measurable sequence field at one coordinate. -/
theorem measurable_coordinate {X : Type*} [MeasurableSpace X] {u : X → H}
    (hu : StronglyMeasurable u) (k : ℤ) : Measurable (fun x => u x k) :=
  ((lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 k).continuous.comp_stronglyMeasurable hu).measurable

/-- Conversely, the finite partial sums converge to the sequence in norm. -/
theorem stronglyMeasurable_of_coordinates {X : Type*} [MeasurableSpace X] {u : X → H}
    (h : ∀ k, Measurable (fun x => u x k)) : StronglyMeasurable u := by
  let v (k : ℤ) (x : X) : H := lp.single 2 k (u x k)
  have hv (k) : StronglyMeasurable (v k) :=
    (lp.singleContinuousLinearMap ℂ (fun _ : ℤ => ℂ) 2 k).continuous.comp_stronglyMeasurable
      (h k).stronglyMeasurable
  apply stronglyMeasurable_of_tendsto (atTop : Filter (Finset ℤ))
    (f := fun s x => ∑ i ∈ s, v i x) (fun s => s.stronglyMeasurable_fun_sum (fun i _ => hv i))
  exact tendsto_pi_nhds.mpr fun x => lp.hasSum_single (by norm_num) (u x)

private def tile (k : ℤ) := (fun ξ : ℝ => ξ + k) '' cell

private theorem shift_embedding (k : ℤ) : MeasurableEmbedding (fun ξ : ℝ => ξ + k) :=
  (MeasurableEquiv.addRight (k : ℝ)).measurableEmbedding

private theorem measurable_tile (k : ℤ) : MeasurableSet (tile k) :=
  (shift_embedding k).measurableSet_image.mpr measurableSet_Ico

private theorem tile_disjoint : Pairwise (fun i j => Disjoint (tile i) (tile j)) := by
  have he {k : ℤ} {x : ℝ} (h : x ∈ tile k) : ⌊x + 1/2⌋ = k := by
    obtain ⟨ξ, ⟨h₁,h₂⟩, rfl⟩ := h
    apply Int.floor_eq_iff.mpr
    constructor <;> linarith
  intro i j h
  exact Set.disjoint_left.mpr fun _ hi hj => h ((he hi).symm.trans (he hj))

private theorem tile_cover : ⋃ k, tile k = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  let k := ⌊x + 1 / 2⌋
  have h : (k : ℝ) ≤ x + 1/2 ∧ x + 1/2 < k + 1 := Int.floor_eq_iff.mp rfl
  exact Set.mem_iUnion.mpr ⟨k, x - k, ⟨by linarith, by linarith⟩, sub_add_cancel _ _⟩

theorem volume_sum :
    (volume : Measure ℝ) = Measure.sum (fun k : ℤ => base.map (fun x : ℝ => x + k)) := by
  calc
    _ = (volume : Measure ℝ).restrict (⋃ k, tile k) := by
      rw [tile_cover, Measure.restrict_univ]
    _ = _ := by
      rw [Measure.restrict_iUnion tile_disjoint measurable_tile]
      apply congrArg Measure.sum
      exact funext fun k => ((measurePreserving_add_right volume (k : ℝ)).restrict_image_emb
        (shift_embedding k) cell).map_eq.symm

/-- Transfer a statement between the whole line and all integer translates
of almost every base frequency. -/
theorem ae_cell_iff {p : ℝ → Prop} :
    (∀ᵐ x ∂volume, p x) ↔ ∀ᵐ ξ ∂base, ∀ k : ℤ, p (ξ + k) := by
  conv_lhs => rw [volume_sum, Measure.ae_sum_iff]
  rw [ae_all_iff]
  exact forall_congr' fun k => (shift_embedding k).ae_map_iff

theorem lintegral_cell {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x = ∫⁻ ξ, ∑' k : ℤ, f (ξ + k) ∂base := by
  conv_lhs => rw [volume_sum, lintegral_sum_measure]
  rw [lintegral_tsum (f := fun (k : ℤ) (x : ℝ) => f (x + k))
    (fun k => (hf.comp (shift_embedding k).measurable).aemeasurable)]
  exact tsum_congr fun k => (shift_embedding k).lintegral_map f

theorem enorm_sq (x : H) : ‖x‖ₑ ^ 2 = ∑' k, ‖x k‖ₑ ^ 2 := by
  have hs : HasSum (fun i => ‖x i‖ ^ 2) (‖x‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.hasSum_norm (by simp : 0 < (2 : ENNReal).toReal) x
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) 2, ← hs.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs.summable]
  exact tsum_congr fun k => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem mem_seq {x : ℤ → ℂ} (h : ∑' k, ‖x k‖ₑ ^ 2 < ∞) : Memℓp x 2 := by
  rw [memℓp_gen_iff (by simp : 0 < (2 : ENNReal).toReal)]
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, ENNReal.toReal_pow, toReal_enorm]
    using ENNReal.summable_toReal h.ne

/-- The extension by zero is needed only at exceptional points. -/
def seqOf (x : ℤ → ℂ) : H :=
  if h : ∑' k, ‖x k‖ₑ ^ 2 < ∞ then ⟨x, mem_seq h⟩ else 0

theorem seqOf_apply {x : ℤ → ℂ} (h : ∑' k, ‖x k‖ₑ ^ 2 < ∞) (k : ℤ) :
    seqOf x k = x k := by rw [seqOf, dite_eq_left h]

theorem seqOf_measurable {X : Type*} [MeasurableSpace X] {u : X → ℤ → ℂ}
    (hu : ∀ k, Measurable (fun x => u x k)) :
    StronglyMeasurable (fun x => seqOf (u x)) := by
  apply stronglyMeasurable_of_coordinates
  intro k
  have hm : Measurable (fun x => ∑' j, ‖u x j‖ₑ ^ 2) := Measurable.tsum (fun j => (hu j).enorm.pow_const 2)
  have he (x : X) : seqOf (u x) k = if ∑' j, ‖u x j‖ₑ ^ 2 < ∞ then u x k else 0 := by
    unfold seqOf
    split <;> rfl
  simp_rw [he]
  exact Measurable.ite (measurableSet_lt hm measurable_const) (hu k) measurable_const

theorem eLpNorm_cell {f : ℝ → ℂ} (hf : Measurable f) {u : ℝ → H} (hu : StronglyMeasurable u)
    (he : ∀ᵐ ξ ∂base, ∀ k : ℤ, u ξ k = f (ξ + k)) :
    eLpNorm f 2 volume = eLpNorm u 2 base := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hf.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hu.aestronglyMeasurable, ENNReal.toReal_ofNat]
  simp only [ENNReal.rpow_ofNat]
  rw [lintegral_cell (hf.enorm.pow_const 2)]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [he] with ξ h
  rw [enorm_sq]
  exact tsum_congr fun k => by rw [h k]

theorem seqOf_ae (f : Wavelets.H) :
    ∀ᵐ ξ ∂base, ∀ k : ℤ, seqOf (fun i => f (ξ + i)) k = f (ξ + k) := by
  have hm := (Lp.stronglyMeasurable f).measurable
  have he : eLpNorm f 2 volume ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero (Lp.aestronglyMeasurable f)
  rw [lintegral_cell (hm.enorm.pow_const 2)] at he
  have hs : Measurable (fun x : ℝ => ∑' k : ℤ, ‖f (x + k)‖ₑ ^ 2) := Measurable.tsum (fun k : ℤ =>
    (hm.comp (shift_embedding k).measurable).enorm.pow_const 2)
  filter_upwards [ae_lt_top (μ := base) hs (he ▸ (ENNReal.pow_lt_top (n := 2) (Lp.memLp f).eLpNorm_lt_top).ne)]
    with ξ h
  exact seqOf_apply h

theorem fibers_memLp (f : Wavelets.H) :
    MemLp (fun ξ : ℝ => seqOf (fun i => f (ξ + i))) 2 base := by
  have hm := (Lp.stronglyMeasurable f).measurable
  have hu := seqOf_measurable (u := fun ξ : ℝ => fun i : ℤ => f (ξ + i))
    (fun k => hm.comp (shift_embedding k).measurable)
  rw [memLp_iff, ← eLpNorm_cell hm hu (seqOf_ae f)]
  exact (Lp.memLp f).eLpNorm_lt_top

def fibers (f : Wavelets.H) : Sections := (fibers_memLp f).toLp _

theorem fibers_apply (f : Wavelets.H) :
    ∀ᵐ ξ ∂base, ∀ k : ℤ, fibers f ξ k = f (ξ + k) := by
  filter_upwards [(fibers_memLp f).coeFn_toLp, seqOf_ae f] with ξ h₁ h₂
  unfold fibers
  rw [h₁]
  exact h₂

def fiberIsometry : Wavelets.H →ₗᵢ[ℂ] Sections where
  toFun := fibers
  map_add' f g := by
    refine Lp.ext ?_
    filter_upwards [fibers_apply (f + g), fibers_apply f, fibers_apply g,
      Lp.coeFn_add (fibers f) (fibers g), ae_cell_iff.mp (Lp.coeFn_add f g)]
      with ξ h₀ hf hg ha hs
    rw [ha, Pi.add_apply]
    apply lp.ext
    funext k
    rw [lp.coeFn_add, Pi.add_apply, h₀, hf, hg, hs]
    rfl
  map_smul' c f := by
    refine Lp.ext ?_
    filter_upwards [fibers_apply (c • f), fibers_apply f, Lp.coeFn_smul c (fibers f),
      ae_cell_iff.mp (Lp.coeFn_smul c f)] with ξ h₀ hf ha hs
    rw [RingHom.id_apply, ha, Pi.smul_apply]
    apply lp.ext
    funext k
    rw [lp.coeFn_smul, Pi.smul_apply, h₀, hf, hs]
    rfl
  norm_map' f := by
    rw [Lp.norm_def, Lp.norm_def]
    exact congrArg ENNReal.toReal (eLpNorm_cell (Lp.stronglyMeasurable f).measurable
      (Lp.stronglyMeasurable (fibers f)) (fibers_apply f)).symm

theorem fiberIsometry_surjective : Function.Surjective fiberIsometry := by
  intro u
  let g (k : ℤ) (x : ℝ) := u (x - k) k
  have hg (k : ℤ) : Measurable (g k) :=
    (measurable_coordinate (Lp.stronglyMeasurable u) k).comp (measurable_id.sub_const _)
  have he : Pairwise fun i j => Set.EqOn (g i) (g j) (tile i ∩ tile j) := by
    intro i j hij x hx
    exact (Set.disjoint_left.mp (tile_disjoint hij) hx.1 hx.2).elim
  obtain ⟨f,hf,hg'⟩ := exists_measurable_piecewise tile measurable_tile g hg he
  have hu : ∀ᵐ ξ ∂base, ∀ k : ℤ, u ξ k = f (ξ + k) := by
    filter_upwards [ae_restrict_mem (μ := volume) (show MeasurableSet cell from measurableSet_Ico)]
      with ξ hξ
    intro k
    rw [hg' k (show ξ + k ∈ tile k from ⟨ξ, hξ, rfl⟩)]
    simp [g]
  have hm : MemLp f 2 volume := by
    rw [memLp_iff, eLpNorm_cell hf (Lp.stronglyMeasurable u) hu]
    exact (Lp.memLp u).eLpNorm_lt_top
  refine ⟨hm.toLp f, Lp.ext ?_⟩
  filter_upwards [fibers_apply (hm.toLp f), ae_cell_iff.mp hm.coeFn_toLp, hu]
    with ξ ha hb hc
  change fibers (hm.toLp f) ξ = u ξ
  exact lp.ext (funext fun k => (ha k).trans ((hb k).trans (hc k).symm))

/-- The frequency-side unitary identification of the real line with the sequence fibers. -/
def fiberize : Wavelets.H ≃ₗᵢ[ℂ] Sections :=
  LinearIsometryEquiv.ofSurjective fiberIsometry fiberIsometry_surjective

theorem fiberize_apply (f : Wavelets.H) :
    ∀ᵐ ξ ∂base, ∀ k : ℤ, fiberize f ξ k = f (ξ + k) := fibers_apply f

theorem assemble_apply (g : Sections) :
    ∀ᵐ ξ ∂base, ∀ k : ℤ, fiberize.symm g (ξ + k) = g ξ k := by
  have h := fiberize_apply (fiberize.symm g)
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  exact h.mono (fun _ hx k => (hx k).symm)

end Wavelets.Fiber
