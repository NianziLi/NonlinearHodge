import NonlinearBKNMorphism.Geometry.HarmonicMetric.ActionDefect

/-!
# Holomorphic action coordinates for the metric defect
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Principal
open Filter Subfibrations Coupling.Global Bochner HarmonicMetric.DetMetric RicciGenerator
open scoped Manifold ContDiff Topology

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000

variable {E Y : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace Y] [ChartedSpace E Y]
  [IsManifold 𝓘(ℂ,E) 1 Y] (Ω : TwoForm E Y)
  (hΩ : Subfibrations.Hermitian (baseComplex E Y) Ω)

local notation "C" => 𝓘(ℂ,E)
local notation "R" => 𝓘(ℝ,E)


namespace Moment


open NonlinearHodge.PaperGeometry
open private firstAxis secondAxis from
  NonlinearBKNMorphism.Geometry.KahlerFibrations.EqualityOfInducedConnections

variable {H : ComplexManifold.{0}} [Group H.carrier] [MulAction H.carrier Y]
  (ha : MDifferentiable ((𝓘(ℂ,H.model)).prod 𝓘(ℂ,E)) 𝓘(ℂ,E)
    (fun p : H.carrier × Y => p.1 • p.2))

local notation "T" => H.model
local notation "o" => (1 : H.carrier)
local notation "u" => (chartAt T o o)

def action (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [ChartedSpace E Y] (y : Y) (z : H.model × E) : E :=
  chartAt E y ((chartAt T o).symm z.1 • (chartAt E y).symm z.2)

omit [FiniteDimensional ℂ E] [IsManifold C 1 Y] in
theorem centered (y : Y) : action (H := H) E y (u,chartAt E y y) = chartAt E y y := by
  simp only [action,OpenPartialHomeomorph.left_inv _ (mem_chart_source _ _),one_smul]

include ha

theorem smooth (y : Y) :
    ContDiffAt ℂ ∞ (action (H := H) E y) (u,chartAt E y y) := by
  let _ : ChartedSpace (T × E) (H.carrier × Y) := prodChartedSpace T H.carrier E Y
  let _ : IsManifold 𝓘(ℂ,T × E) 1 (H.carrier × Y) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod H.carrier Y
  rw [← modelWithCornersSelf_prod] at ha
  let _ := complexAtlasSmooth (T × E) (H.carrier × Y)
  let _ := complexAtlasSmooth E Y
  let a := chartAt (T × E) (o,y)
  have ht : (o,y) ∈ a.source := mem_chart_source _ _
  have hv : ContMDiffAt 𝓘(ℂ,T × E) 𝓘(ℂ,T × E) ∞ a.symm (a (o,y)) :=
    contMDiffOn_chart_symm.contMDiffAt (a.open_target.mem_nhds (a.map_source ht))
  have h := ((holomorphic_smooth ha) _).comp _ hv
  have hy : (a.symm (a (o,y))).1 • (a.symm (a (o,y))).2 ∈ (chartAt E y).source := by
    rw [a.left_inv ht,one_smul]
    exact mem_chart_source _ _
  have hc : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (chartAt E y)
      (((fun p : H.carrier × Y => p.1 • p.2) ∘ a.symm) (a (o,y))) :=
    contMDiffOn_chart.contMDiffAt ((chartAt E y).open_source.mem_nhds hy)
  exact contMDiffAt_iff_contDiffAt.mp (hc.comp (a (o,y)) h)

theorem vertical (y : Y) (w : E) :
    fderiv ℝ (action (H := H) E y) (u,chartAt E y y) (0,w) = w := by
  let e := action (H := H) E y
  let c := chartAt E y
  have he : (e ∘ Prod.mk u) =ᶠ[𝓝 (c y)] id := by
    filter_upwards [c.open_target.eventually_mem (c.map_source (mem_chart_source E y))] with x hx
    simp only [e,action,Function.comp_apply,OpenPartialHomeomorph.left_inv _
      (mem_chart_source T o),one_smul]
    exact c.right_inv hx
  have h := (((smooth ha y).restrict_scalars ℝ).differentiableAt (by simp)).hasFDerivAt
  have h' := h.comp (c y) ((hasFDerivAt_const (𝕜 := ℝ) (x := c y) u).prodMk
    (hasFDerivAt_id (𝕜 := ℝ) (c y)))
  exact DFunLike.congr_fun (h'.unique ((hasFDerivAt_id (𝕜 := ℝ) (c y)).congr_of_eventuallyEq he)) w

theorem horizontal (y : Y) (v : H.model) :
    fderiv ℝ (action (H := H) E y) (u,chartAt E y y) (v,0) =
      D T E (fun g : H.carrier => g • y) o v := by
  let a := fun g : H.carrier => g • y
  let c := chartAt E y
  let b := chartAt T o
  have ht : MDifferentiableAt 𝓘(ℝ,T) 𝓘(ℝ,E) a o :=
    (smoothAt_of_complex (holomorphic_smooth (fun g => (firstAxis (ha (g,y))).1) o)).mdifferentiableAt (by simp)
  have hD : D T E a o = fderiv ℝ (c ∘ a ∘ b.symm) u := by
    unfold D mfderiv
    rw [ite_eq_left ht,modelWithCornersSelf_coe,Set.range_id,fderivWithin_univ]
    change fderiv ℝ ((chartAt E (a o)) ∘ a ∘ b.symm) u = _
    rw [show a o = y from one_smul _ y]
  have he : (fun x : T => action (H := H) E y (x,c y)) = c ∘ a ∘ b.symm := by
    funext x
    simp only [action,c,a,b,Function.comp_apply,OpenPartialHomeomorph.left_inv _ (mem_chart_source E y)]
  have h := (((smooth ha y).restrict_scalars ℝ).differentiableAt (by simp)).hasFDerivAt
  have h' := h.comp u ((hasFDerivAt_id (𝕜 := ℝ) u).prodMk
    (hasFDerivAt_const (𝕜 := ℝ) (x := u) (c y)))
  change _ = D T E a o v
  rw [hD,← he]
  exact (DFunLike.congr_fun h'.fderiv v).symm

def ratio (w : Y → ℝ) (x : H.model) (y : Y) :=
  defect Ω w (fun t => (chartAt T o).symm x • t) y

include hΩ in
theorem germ (w : Y → ℝ) (y : Y) :
    let c := chartAt E y
    let φ := action (H := H) E y
    jacobian φ (u,c y) ≠ 0 ∧
    ∀ᶠ z in 𝓝 (u,c y), modelLog w y Ω (φ z) + Real.log (‖jacobian φ z‖ ^ 2) =
      ratio (H := H) Ω w z.1 (c.symm z.2) + modelLog w y Ω z.2 := by
  let c := chartAt E y
  let b := chartAt T o
  let φ := action (H := H) E y
  let a := fun x : H.model => fun t : Y => b.symm x • t
  have ht : ContinuousAt (fun z : H.model × E => a z.1 (c.symm z.2)) (u,c y) := by
    have ht' : ContinuousAt (fun z : H.model × E => (b.symm z.1,c.symm z.2)) (u,c y) :=
      (b.symm.continuousAt (b.map_source (mem_chart_source T o))).prodMap
        (c.symm.continuousAt (c.map_source (mem_chart_source E y)))
    exact ha.continuous.continuousAt.comp ht'
  have hy : a u (c.symm (c y)) ∈ c.source := by
    simp only [a,b,c,OpenPartialHomeomorph.left_inv _ (mem_chart_source _ _),one_smul]
    exact mem_chart_source E y
  have hg : ∀ᶠ z in 𝓝 (u,c y), jacobian φ z ≠ 0 ∧
      modelLog w y Ω (φ z) + Real.log (‖jacobian φ z‖ ^ 2) =
      ratio (H := H) Ω w z.1 (c.symm z.2) + modelLog w y Ω z.2 := by
    filter_upwards [ht.eventually (c.open_source.eventually_mem hy),
      (continuous_snd.tendsto (u,c y)).eventually
        (c.open_target.eventually_mem (c.map_source (mem_chart_source _ _)))] with z hz hc
    have hh : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) (a z.1) :=
      fun t => (secondAxis (ha (b.symm z.1,t))).1
    have hI (t : Y) : Function.Injective (coordinateOperator E (a z.1) t) := by
      let r := fun s : Y => (b.symm z.1)⁻¹ • s
      have hr : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) r (a z.1 t) :=
        (secondAxis (ha ((b.symm z.1)⁻¹,a z.1 t))).1
      have h := mfderiv_comp t hr (hh t)
      rw [show r ∘ a z.1 = id by funext x; exact inv_smul_smul _ x,mfderiv_id] at h
      exact Function.LeftInverse.injective (g := (show E →L[ℂ] E from
        mfderiv 𝓘(ℂ,E) 𝓘(ℂ,E) r (a z.1 t))) (fun v => (DFunLike.congr_fun h v).symm)
    obtain ⟨hn,he⟩ := defect_chart Ω hΩ w (a z.1) hh hI y z.2 hc hz
    exact ⟨det_ne_zero hn,he⟩
  exact ⟨hg.self_of_nhds.1,hg.mono (fun _ h => h.2)⟩

end Moment
end NonlinearBKNMorphism.Polarized.Principal
