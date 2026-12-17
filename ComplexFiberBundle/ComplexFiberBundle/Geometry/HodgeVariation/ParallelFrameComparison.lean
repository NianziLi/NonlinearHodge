import ComplexFiberBundle.Geometry.HodgeVariation.ParallelGaugeRatios
import ComplexFiberBundle.Geometry.HodgeVariation.ParallelFrameSmooth
import ComplexFiberBundle.Geometry.HodgeVariation.ParallelColumns

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {Q E S G ι κ κ₀ η Z : Type*}
  [TopologicalSpace Q] [TopologicalSpace S] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  {A : Atlas Q E S G ι} {j : CurveAtlas S κ} {D : Charts S (Fin 2 → ℝ) κ₀}
  {H : Charts G Z η} {e : η} {u : FixedTensor ι E Z}
  {M : LieCharts G} [IsTopologicalGroup G] [FiniteDimensional ℂ Z]

variable {δ : Type*} {j' : CurveAtlas S δ} {v : FixedTensor ι E Z}
  {U : FramedAtlas A j H u} {V : FramedAtlas A j' H v} {pr : Principal A D H}
  {hg : ComplexSemisimple H e} {a b : Connection M S} {f₀ f₁ : Frame A}
  {p q : κ → ℂ → Z} {p' q' : δ → ℂ → Z}

theorem ReadsVelocity.columns (h : ReadsVelocity U pr hg a f₀ p q)
    (i : κ) (z : ℂ) (hz : z ∈ (j.e i).target) :
    letI := hg.chartRing
    letI := hg.chartAlgebra
    let g := fun w => hg.adjointEquiv (movingRatio U pr a f₀ i ((j.e i).symm z) w)
    ∀ᶠ w in 𝓝 z, ∀ y, PlaneParts (fun t => g t y) w (-⁅p i w,g w y⁆) (-⁅q i w,g w y⁆) := by
  let := hg.chartRing
  let := hg.chartAlgebra
  intro g
  filter_upwards [h i z hz] with w hw
  intro y
  exact adjoint_plane_parts hg hw.1 hw.2.1 y _ _ hw.2.2

/-- Equal flat classes compare two, possibly distinct, complex structures
on the same marked surface. No choice of a common holomorphic atlas or a
smooth gauge between the original pointwise frames is required. -/
theorem parallel_frame_comparison (h₀ : ReadsVelocity U pr hg a f₀ p q)
    (h₁ : ReadsVelocity V pr hg b f₁ p' q')
    (heq : Quot.mk (DeRhamCharts.Gauge M S) a = Quot.mk _ b)
    (hcoord : ∀ i k z, z ∈ (j.e i).target → (j.e i).symm z ∈ (j'.e k).source →
      ContDiffAt ℝ ∞ (fun w => j'.e k ((j.e i).symm w)) z)
    (hp : ∀ i z, z ∈ (j.e i).target → ∀ l : Z →ₗ[ℂ] ℂ, ContDiffAt ℝ ∞ (fun w => l (p i w)) z)
    (hq : ∀ i z, z ∈ (j.e i).target → ∀ l : Z →ₗ[ℂ] ℂ, ContDiffAt ℝ ∞ (fun w => l (q i w)) z)
    (hp' : ∀ i z, z ∈ (j'.e i).target → ∀ l : Z →ₗ[ℂ] ℂ, ContDiffAt ℝ ∞ (fun w => l (p' i w)) z)
    (hq' : ∀ i z, z ∈ (j'.e i).target → ∀ l : Z →ₗ[ℂ] ℂ, ContDiffAt ℝ ∞ (fun w => l (q' i w)) z) :
    letI := hg.chartRing
    letI := hg.chartAlgebra
    ∃ E₀ : κ → δ → S → Z ≃ₗ[ℂ] Z,
      (∀ i k x y t, E₀ i k x ⁅y,t⁆ = ⁅E₀ i k x y,E₀ i k x t⁆) ∧
      (∀ i k m n x, x ∈ (j.e i).source → x ∈ (j'.e k).source →
        x ∈ (j.e m).source → x ∈ (j'.e n).source → ∀ y,
        E₀ i k x ((V.asAdjoint pr hg).g k n x y) =
          (U.asAdjoint pr hg).g i m x (E₀ m n x y)) ∧
      (∀ i k z, z ∈ (j.e i).target → (j.e i).symm z ∈ (j'.e k).source →
        ∀ y (l : Z →ₗ[ℂ] ℂ),
          ContDiffAt ℝ ∞ (fun w => l (E₀ i k ((j.e i).symm w) y)) z ∧
          ContDiffAt ℝ ∞ (fun w => l ((E₀ i k ((j.e i).symm w)).symm y)) z) ∧
      ∀ i k z, z ∈ (j.e i).target → (j.e i).symm z ∈ (j'.e k).source →
        let ζ := fun w => j'.e k ((j.e i).symm w)
        let M₀ := fun w => E₀ i k ((j.e i).symm w)
        ∀ r s : ℂ, ScalarBar (fun w => conj (ζ w)) z (conj r) → ScalarBar ζ z s →
          ∀ y, DzAt (fun w => M₀ w y) z
            (M₀ z ⁅r • p' k (ζ z) + conj s • q' k (ζ z),y⁆ - ⁅p i z,M₀ z y⁆) ∧
            DbarAt (fun w => M₀ w y) z
            (M₀ z ⁅s • p' k (ζ z) + conj r • q' k (ζ z),y⁆ - ⁅q i z,M₀ z y⁆) := by
  let := hg.chartRing
  let := hg.chartAlgebra
  obtain ⟨E₀,hl,hg₀,hr⟩ := parallel_gauge_ratios U V pr hg f₀ f₁ heq
  refine ⟨E₀,hl,hg₀,?_,?_⟩
  · intro i k z hz hk y l
    let x := (j.e i).symm z
    let ζ := fun w => j'.e k ((j.e i).symm w)
    let g := fun w => hg.adjointEquiv (movingRatio U pr a f₀ i x w)
    let h := fun w => hg.adjointEquiv (movingRatio V pr b f₁ k x w)
    have hz' : ζ z ∈ (j'.e k).target := (j'.e k).map_source hk
    have he : (j'.e k).symm (ζ z) = x := (j'.e k).left_inv hk
    have hh := h₁.columns k (ζ z) hz'
    rw [he] at hh
    obtain ⟨T,hT⟩ := hr i k z hz hk
    have hd := parallel_columns_smooth (g := g) (h := h) (ζ := ζ) T
      (parallel_frame_smooth (g := g) (hp i z hz) (hq i z hz) (h₀.columns i z hz))
      (parallel_frame_smooth (g := h) (hp' k (ζ z) hz') (hq' k (ζ z) hz') hh)
      (hcoord i k z hz hk) y l
    refine ⟨hd.1.congr_of_eventuallyEq ?_,hd.2.congr_of_eventuallyEq ?_⟩
    · exact hT.mono fun _ hw => congrArg (fun F : Z ≃ₗ[ℂ] Z => l (F y)) hw
    · exact hT.mono fun _ hw => congrArg (fun F : Z ≃ₗ[ℂ] Z => l (F.symm y)) hw
  · intro i k z hz hk ζ M₀ r s hu hv y
    let x := (j.e i).symm z
    let g := fun w => hg.adjointEquiv (movingRatio U pr a f₀ i x w)
    let h := fun w => hg.adjointEquiv (movingRatio V pr b f₁ k x w)
    have hz' : ζ z ∈ (j'.e k).target := (j'.e k).map_source hk
    have he : (j'.e k).symm (ζ z) = x := (j'.e k).left_inv hk
    have hh := h₁.columns k (ζ z) hz'
    rw [he] at hh
    obtain ⟨T,hT⟩ := hr i k z hz hk
    have hd := parallel_columns_velocity (g := g) (h := h) (ζ := ζ) T
      (h₀.columns i z hz).self_of_nhds hh.self_of_nhds hu hv y
    have ht : M₀ z = (h (ζ z)).symm.trans (T.trans (g z)) := hT.self_of_nhds
    rw [ht]
    have hdz := plane_of_dz_bar hd.1 hd.2
    let f := fun w => M₀ w y
    have hp₀ : PlaneParts f z
        (((h (ζ z)).symm.trans (T.trans (g z))) ⁅r • p' k (ζ z) + conj s • q' k (ζ z),y⁆ -
          ⁅p i z,((h (ζ z)).symm.trans (T.trans (g z))) y⁆)
        (((h (ζ z)).symm.trans (T.trans (g z))) ⁅s • p' k (ζ z) + conj r • q' k (ζ z),y⁆ -
          ⁅q i z,((h (ζ z)).symm.trans (T.trans (g z))) y⁆) :=
      fun l => (hdz l).congr_of_eventuallyEq (hT.mono fun _ hw =>
        congrArg (fun F : Z ≃ₗ[ℂ] Z => l (F y)) hw)
    exact ⟨hp₀.dz,hp₀.bar⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
end
