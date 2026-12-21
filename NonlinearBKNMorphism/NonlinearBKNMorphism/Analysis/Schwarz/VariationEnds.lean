import NonlinearBKNMorphism.Analysis.Schwarz.RawParallel
import NonlinearBKNMorphism.Analysis.ChernLu.NormalFrames

/-!
# Compatible end data for holomorphic variations

At a time b the axes of a variation through q have derivatives b times
a unitary frame. Only the germ at the origin is used. We prove that this
condition has the same content in every chart containing q.
-/

noncomputable section
namespace NonlinearBKNMorphism.Schwarz

open ChernLu.Normal Complex Filter Bochner NonlinearHodge.PaperGeometry Sections
open scoped Manifold Topology ContDiff

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] [TopologicalSpace S] [ChartedSpace B S]
    [IsManifold 𝓘(ℂ,B) 1 S]
    (Ω : Subfibrations.TwoForm B S) (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)

def VariationEnds (b : ℝ) (q : S) (Z : Index B → ℂ → S) : Prop :=
  (∀ i, Z i 0 = q) ∧
  (∀ i, ∀ᶠ z in 𝓝 (0 : ℂ), MDifferentiableAt 𝓘(ℂ,ℂ) 𝓘(ℂ,B) (Z i) z) ∧
  (b = 0 → ∀ i, ∀ᶠ z in 𝓝 0, Z i z = q) ∧
  ∃ w : Index B → Model B, (∀ i j, inner ℂ (w i) (w j) = if i = j then 1 else 0) ∧
    ∀ i, deriv (position Ω hΩ q ∘ Z i) 0 = (b:ℂ) • w i

variable {b : ℝ} {q : S} {Z : Index B → ℂ → S}

theorem VariationEnds.smooth {Ω : Subfibrations.TwoForm B S}
    {hΩ : Subfibrations.Hermitian (baseComplex B S) Ω}
    (hZ : VariationEnds Ω hΩ b q Z) (s : S) (hq : q ∈ (chartAt B s).source)
    (i : Index B) : ContDiffAt ℂ ∞ (position Ω hΩ s ∘ Z i) 0 := by
  have he : ∀ᶠ z in 𝓝 (0 : ℂ), Z i z ∈ (chartAt B s).source :=
    (hZ.2.1 i).self_of_nhds.continuousAt.preimage_mem_nhds
      ((chartAt B s).open_source.mem_nhds (by rw [hZ.1 i]; exact hq))
  have hd : ∀ᶠ z in 𝓝 (0 : ℂ), DifferentiableAt ℂ (position Ω hΩ s ∘ Z i) z := by
    filter_upwards [he, hZ.2.1 i] with z hz h
    have h' := mdifferentiableAt_iff_differentiableAt.mp ((chart_hol s hz).comp z h)
    exact (unitary Ω hΩ s).differentiableAt.comp z h'
  obtain ⟨U,hU,ho,h0⟩ := mem_nhds_iff.mp hd
  have hu : DifferentiableOn ℂ (position Ω hΩ s ∘ Z i) U := fun z hz =>
    (show DifferentiableAt ℂ _ z from hU hz).differentiableWithinAt
  exact (hu.contDiffOn ho).contDiffAt (ho.mem_nhds h0)

private theorem position_derivative (s : S) {f : ℂ → S}
    (hf : MDifferentiableAt 𝓘(ℂ,ℂ) 𝓘(ℂ,B) f 0)
    (hq : f 0 ∈ (chartAt B s).source) :
    deriv (position Ω hΩ s ∘ f) 0 =
      unitary Ω hΩ s (chartD (B := B) s (f 0) (mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,B) f 0 (1 : ℂ))) := by
  have h := mfderiv_comp _ (chart_hol s hq) hf
  rw [mfderiv_eq_fderiv] at h
  have h1 : deriv ((chartAt B s) ∘ f) 0 =
      chartD (B := B) s (f 0) (mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,B) f 0 (1 : ℂ)) := DFunLike.congr_fun h (1 : ℂ)
  have hd := mdifferentiableAt_iff_differentiableAt.mp ((chart_hol s hq).comp _ hf)
  rw [← h1]
  exact ((unitary Ω hΩ s).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _
    hd.hasDerivAt).deriv

private theorem derivative_change (s : S) (hq : q ∈ (chartAt B s).source)
    {f : ℂ → S} (h0 : f 0 = q)
    (hf : MDifferentiableAt 𝓘(ℂ,ℂ) 𝓘(ℂ,B) f 0) :
    rawMap Ω hΩ s (position Ω hΩ s q) (deriv (position Ω hΩ s ∘ f) 0) =
      deriv (position Ω hΩ q ∘ f) 0 := by
  subst q
  rw [position_derivative Ω hΩ s hf hq,
    position_derivative Ω hΩ (f 0) hf (mem_chart_source B _)]
  let v : B := mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,B) f 0 (1 : ℂ)
  change rawMap Ω hΩ s _ (unitary Ω hΩ s (chartD s (f 0) v)) =
    unitary Ω hΩ (f 0) (chartD (f 0) (f 0) v)
  rw [chartD_center]
  exact rawMap_apply Ω hΩ s _ hq _

theorem variationEnds_iff (s : S) (hq : q ∈ (chartAt B s).source) :
    VariationEnds Ω hΩ b q Z ↔
      (∀ i, Z i 0 = q) ∧
      (∀ i, ∀ᶠ z in 𝓝 (0 : ℂ), MDifferentiableAt 𝓘(ℂ,ℂ) 𝓘(ℂ,B) (Z i) z) ∧
      (b = 0 → ∀ i, ∀ᶠ z in 𝓝 0, Z i z = q) ∧
      ∃ w : Index B → Model B, (∀ i j,
        inner ℂ (rawMetric Ω hΩ s (position Ω hΩ s q) (w i)) (w j) =
          if i = j then 1 else 0) ∧
        ∀ i, deriv (position Ω hΩ s ∘ Z i) 0 = (b:ℂ) • w i := by
  let R := rawMap Ω hΩ s (position Ω hΩ s q)
  have he (v w) : inner ℂ (rawMetric Ω hΩ s (position Ω hΩ s q) v) w =
      inner ℂ (R v) (R w) := ContinuousLinearMap.adjoint_inner_left R w (R v)
  have hr : Function.Surjective R := by
    intro v
    obtain ⟨u,rfl⟩ := (unitary Ω hΩ q).surjective v
    exact ⟨_, rawMap_apply Ω hΩ s q hq u⟩
  have hi : Function.Injective R :=
    (LinearMap.injective_iff_surjective (f := R.toLinearMap)).mpr hr
  constructor
  · rintro ⟨h0,hd,hb,w,hw,hv⟩
    choose w' hw' using fun i => hr (w i)
    refine ⟨h0,hd,hb,w',fun i j => ?_,fun i => hi ?_⟩
    · rw [he,hw',hw',hw]
    · rw [map_smul,hw',← hv]
      exact derivative_change Ω hΩ s hq (h0 i) (hd i).self_of_nhds
  · rintro ⟨h0,hd,hb,w,hw,hv⟩
    refine ⟨h0,hd,hb,fun i => R (w i),fun i j => ?_,fun i => ?_⟩
    · exact (he _ _).symm.trans (hw i j)
    · rw [← derivative_change Ω hΩ s hq (h0 i) (hd i).self_of_nhds,hv,map_smul]

/-- A family linear in one chart gives intrinsic admissible initial data. -/
theorem linear_variationEnds (s : S) (hq : q ∈ (chartAt B s).source) (a : ℝ)
    (w : Index B → Model B) (hw : ∀ i j,
      inner ℂ (rawMetric Ω hΩ s (position Ω hΩ s q) (w i)) (w j) = if i = j then 1 else 0) :
    VariationEnds Ω hΩ a q (fun i z => (chartAt B s).symm
      ((unitary Ω hΩ s).symm (position Ω hΩ s q + z • ((a:ℂ) • w i)))) := by
  let c := chartAt B s
  let U := unitary Ω hΩ s
  let V := fun i (z : ℂ) => position Ω hΩ s q + z • ((a:ℂ) • w i)
  let L := fun i z => U.symm (V i z)
  have h0 (i) : L i 0 = c q := by simp [L,V,position,U,c]
  have hd (i) : Differentiable ℂ (L i) := by unfold L V; fun_prop
  have ht (i) : ∀ᶠ z in 𝓝 0, L i z ∈ c.target :=
    (hd i 0).continuousAt.preimage_mem_nhds
      (c.open_target.mem_nhds (by rw [h0]; exact c.map_source hq))
  apply (variationEnds_iff Ω hΩ s hq).mpr
  refine ⟨fun i => ?_,fun i => ?_,?_,w,hw,fun i => ?_⟩
  · change c.symm (L i 0) = q
    rw [h0,c.left_inv hq]
  · filter_upwards [ht i] with z hz
    exact (symm_hol s hz).comp z (mdifferentiableAt_iff_differentiableAt.mpr (hd i z))
  · intro ha i
    filter_upwards with z
    simp only [ha,ofReal_zero,zero_smul,smul_zero,add_zero,position,
      ContinuousLinearEquiv.symm_apply_apply,(chartAt B s).left_inv hq]
  · have he : (position Ω hΩ s ∘ (c.symm ∘ L i)) =ᶠ[𝓝 0] V i := by
      filter_upwards [ht i] with z hz
      change U (c (c.symm (L i z))) = V i z
      rw [c.right_inv hz]
      exact U.apply_symm_apply _
    refine he.deriv_eq.trans ?_
    have hv := ((hasDerivAt_id' (0 : ℂ)).smul_const ((a:ℂ) • w i)).const_add (position Ω hΩ s q)
    rw [one_smul] at hv
    exact hv.deriv

/-- The unitary lines through the final endpoint start the construction. -/
theorem variationEnds_one (q : S) : VariationEnds Ω hΩ 1 q
    (fun i z => (chartAt B q).symm (chartAt B q q + z • unitaryFrame Ω hΩ q i)) := by
  have hw (i j : Index B) :
      inner ℂ (rawMetric Ω hΩ q (position Ω hΩ q q) (axes B i)) (axes B j) =
        if i = j then 1 else 0 := by
    rw [rawMetric_center]
    exact orthonormal_iff_ite.mp (axes B).orthonormal i j
  have h := linear_variationEnds Ω hΩ q (mem_chart_source B q) 1 (axes B) hw
  simpa only [ofReal_one,one_smul,map_add,map_smul,position,
    ContinuousLinearEquiv.symm_apply_apply,unitary_symm_axis] using h

end NonlinearBKNMorphism.Schwarz

