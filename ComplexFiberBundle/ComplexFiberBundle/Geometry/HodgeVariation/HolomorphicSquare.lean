import ComplexFiberBundle.Geometry.HodgeVariation.FullDiskComponents
import ComplexFiberBundle.Geometry.HodgeVariation.AnalyticParameters

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.CompactJet

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {d : ℕ} {K : Set ℂ} {V : Set (Coord d)} {f : Coord d × ℂ → ℂ}

private theorem spatial_scalar (r : List ℂ) (c : ℂ) (g : ℂ → ℂ) :
    spatial r (c • g) = c • spatial r g := by
  induction r with
  | nil => rfl
  | cons v r hr =>
    funext z
    dsimp only [spatial,Pi.smul_apply]
    rw [hr,fderiv_const_smul_field]
    rfl

private theorem parameter_scalar {x : Coord d} {z : ℂ}
    (hf : ContDiffAt ℝ ∞ f (x,z)) (hh : DifferentiableAt ℂ (fun t => f (t,z)) x)
    (c : ℂ) (v : Coord d) :
    parameter f x (c • v) z = c • parameter f x v z := by
  have ht := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const z x)
  have hi := (hf.differentiableAt (by simp)).hasFDerivAt.comp (f := fun t => (t,z)) x ht
  have he (u : Coord d) : parameter f x u z = fderiv ℂ (fun t => f (t,z)) x u :=
    DFunLike.congr_fun (hi.unique (hh.hasFDerivAt.restrictScalars ℝ)) u
  rw [he,he,map_smul]

/-- On a compact disk the finite array of all spatial derivatives through
a fixed order is holomorphic whenever each spatial evaluation is holomorphic
in the parameter and the joint coefficient is smooth. -/
theorem holomorphic_square [CompactSpace K] (μ : Measure K) [IsFiniteMeasure μ]
    (n : ℕ) (ho : IsOpen V)
    (hf : ∀ t ∈ V, ∀ z ∈ K, ∀ᶠ w in 𝓝 z,
      ContDiffAt ℝ ∞ f (t,w) ∧ DifferentiableAt ℂ (fun a => f (a,w)) t) :
    ∃ Y : Coord d → PiLp 2 (fun _ : Index n => Lp ℂ 2 μ), ∀ t ∈ V,
      DifferentiableAt ℂ Y t ∧ ∀ r, ∀ᵐ z : K ∂μ,
        Y t r z = spatial (dirs r) (fun w => f (t,w)) z.val := by
  obtain ⟨Y,hY⟩ := hasDeriv_square (f := f)
    (fun t ht z hz => (hf t ht z hz).mono (fun _ h => h.1)) μ (@dirs n) ho
  refine ⟨Y,fun t ht => ⟨?_,(hY t ht).2.1⟩⟩
  obtain ⟨hd,_,he⟩ := hY t ht
  have hlin (c : ℂ) (v : Coord d) :
      fderiv ℝ Y t (c • v) = c • fderiv ℝ Y t v := by
    ext r
    change ∀ᵐ z : K ∂μ, fderiv ℝ Y t (c • v) r z = (c • fderiv ℝ Y t v r : Lp ℂ 2 μ) z
    filter_upwards [he (c • v) r,he v r,Lp.coeFn_smul c (fderiv ℝ Y t v r)] with z h₁ h₂ h₃
    have hj : parameter f t (c • v) =ᶠ[𝓝 z.val] c • parameter f t v := by
      filter_upwards [hf t ht z.val z.property] with w hw
      exact parameter_scalar hw.1 hw.2 c v
    rw [h₁,h₃,Pi.smul_apply,h₂,spatial_congr hj,spatial_scalar]
    rfl
  let D : Coord d →L[ℂ] PiLp 2 (fun _ : Index n => Lp ℂ 2 μ) :=
    { toFun := fderiv ℝ Y t
      map_add' := map_add _
      map_smul' := hlin
      cont := (fderiv ℝ Y t).continuous }
  exact ⟨D,hasFDerivAt_of_restrictScalars (𝕜 := ℝ) hd.hasFDerivAt rfl⟩

/-- A single parameter neighborhood works on the whole compact window,
keeping a neighborhood in the spatial variable at every point. -/
theorem window_neighborhood {E : Type*} [TopologicalSpace E] {x : E}
    {p : ℂ × E → Prop} (hk : IsCompact K) (h : ∀ z ∈ K, ∀ᶠ y in 𝓝 (z,x), p y) :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ∀ t ∈ U, ∀ z ∈ K, ∀ᶠ w in 𝓝 z, p (w,t) := by
  have hs : K ×ˢ {x} ⊆ interior {y | p y} := by
    rintro ⟨z,t⟩ ⟨hz,ht⟩
    obtain rfl := mem_singleton_iff.mp ht
    exact mem_interior_iff_mem_nhds.mpr (h z hz)
  obtain ⟨O,U,hO,hU,h₁,h₂,h₃⟩ := generalized_tube_lemma hk isCompact_singleton isOpen_interior hs
  refine ⟨U,hU,h₂ (mem_singleton _),fun t ht z hz => ?_⟩
  filter_upwards [hO.mem_nhds (h₁ hz)] with w hw
  exact interior_subset (h₃ (show (w,t) ∈ O ×ˢ U from ⟨hw,ht⟩))

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.CompactJet
end
