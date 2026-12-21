import NonlinearBKNMorphism.Geometry.HarmonicMetric.ActionCoordinates

/-!
# The defect cocycle of a group action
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


variable {J K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K]
  [Group J] [TopologicalSpace J] [ChartedSpace K J]
  (κ : J →* H.carrier) (hk : ContMDiff 𝓘(ℝ,K) 𝓘(ℝ,H.model) ∞ (fun k => κ k))
  (n : ℕ) (w : Y → ℝ)
  (hw : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ w)
  (hi : ∀ k : J, ∀ y : Y, w (κ k • y) = w y)
  (hm : ModelClass Ω w n)
  (hinv : ∀ (k : J) y v t, val Ω (κ k • y)
    ![D E E (fun z => κ k • z) y v,D E E (fun z => κ k • z) y t] = val Ω y ![v,t])


def displacement (g : H.carrier) (y : Y) :=
  defect Ω w (fun z => g • z) y

omit [IsManifold 𝓘(ℂ,E) 1 Y] in
include ha in
theorem cocycle (g h : H.carrier) (y : Y) :
    displacement (H := H) Ω w (g*h) y =
      displacement (H := H) Ω w g (h • y) + displacement (H := H) Ω w h y := by
  let a := fun g : H.carrier => fun t : Y => g • t
  have ht (g : H.carrier) (t : Y) : MDifferentiableAt C C (a g) t :=
    (secondAxis (ha (g,t))).1
  have hi (g : H.carrier) (t : Y) : Function.Injective (coordinateOperator E (a g) t) := by
    have h := mfderiv_comp t (ht g⁻¹ (a g t)) (ht g t)
    rw [show a g⁻¹ ∘ a g = id by funext x; exact inv_smul_smul _ x,mfderiv_id] at h
    exact Function.LeftInverse.injective (g := (show E →L[ℂ] E from
      mfderiv 𝓘(ℂ,E) 𝓘(ℂ,E) (a g⁻¹) (a g t))) (fun v => (DFunLike.congr_fun h v).symm)
  have e : coordinateOperator E (a (g*h)) y =
      (coordinateOperator E (a g) (h • y)).comp (coordinateOperator E (a h) y) := by
    rw [show a (g*h) = a g ∘ a h by funext z; exact mul_smul _ _ z]
    exact mfderiv_comp y (ht g (h • y)) (ht h y)
  change defect Ω w (a (g*h)) y = defect Ω w (a g) (h • y) + defect Ω w (a h) y
  unfold defect
  rw [e,logJac_comp (hi g _) (hi h _),show a (g*h) y = a g (h • y) from mul_smul g h y]
  change _ = _ + (logVolume Ω (h • y) + _ + w (h • y) - _)
  ring

include hΩ ha hw in
theorem displacement_smooth (y : Y) :
    ContMDiffAt 𝓘(ℝ,T) 𝓘(ℝ,ℝ) ∞ (fun g => displacement (H := H) Ω w g y) o := by
  let _ := complexAtlasSmooth E Y
  let _ := realAtlasOfComplex E Y
  let c := chartAt E y
  let φ := action (H := H) E y
  let m := modelLog w y Ω
  let f := fun x z => ratio (H := H) Ω w x (c.symm z)
  have ht := c.map_source (mem_chart_source E y)
  have hm' : ContDiffAt ℝ ∞ m (φ (u,c y)) := by
    rw [show φ (u,c y) = c y from centered y]
    have h₀ := (density_smooth Ω hΩ y).contDiffAt (c.open_target.mem_nhds ht)
    have h₁ : ContMDiffAt R R ∞ c.symm (c y) :=
      contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds ht)
    have h₂ := contMDiffAt_iff_contDiffAt.mp ((hw _).comp _ h₁)
    simpa only [m,modelLog,logDensity,Function.comp_def,c,add_zero] using! h₀.add h₂
  obtain ⟨hn,he⟩ := germ Ω hΩ ha w y

  have hg : ContDiffAt ℝ ∞ (Function.uncurry f) (u,c y) := by
    have hφ := smooth ha y
    have h₁ := (hm'.comp (u,c y) (hφ.restrict_scalars ℝ)).add
      ((((jacobian_smooth hφ).restrict_scalars ℝ).norm_sq ℂ).log
        (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)))
    rw [show φ (u,c y) = c y from centered y] at hm'
    have h₂ : ContDiffAt ℝ ∞ (m ∘ (Prod.snd : T × E → E)) (u,c y) :=
      hm'.comp (u,c y) (f := Prod.snd) contDiffAt_snd
    refine (h₁.sub h₂).congr_of_eventuallyEq ?_
    filter_upwards [he] with z hz using eq_sub_iff_add_eq.mpr hz.symm
  have hf' : ContDiffAt ℝ ∞ (fun x => ratio (H := H) Ω w x y) u := by
    have h := hg.comp u (show ContDiffAt ℝ ∞ (fun x => (x,c y)) u from
      contDiffAt_id.prodMk contDiffAt_const)
    simpa only [Function.comp_def,Function.uncurry,f,c,
      OpenPartialHomeomorph.left_inv _ (mem_chart_source E y)] using! h
  let b := chartAt T o
  have hb : o ∈ b.source := mem_chart_source T o
  let _ := realAtlasOfComplex T H.carrier
  have hc : ContMDiffAt 𝓘(ℝ,T) 𝓘(ℝ,T) ∞ b o :=
    contMDiffOn_chart.contMDiffAt (b.open_source.mem_nhds hb)
  refine ((contMDiffAt_iff_contDiffAt.mpr hf').comp o hc).congr_of_eventuallyEq ?_
  filter_upwards [b.open_source.eventually_mem hb] with g hg'
  change displacement (H := H) Ω w g y = displacement (H := H) Ω w (b.symm (b g)) y
  rw [b.left_inv hg']

omit [TopologicalSpace J] in
include hΩ ha hi hinv in
theorem conjugate (k : J) (g : H.carrier) (y : Y) :
    displacement (H := H) Ω w g (κ k • y) =
      displacement (H := H) Ω w ((κ k)⁻¹ * g * κ k) y := by
  have h₀ (k : J) (x : Y) : displacement (H := H) Ω w (κ k) x = 0 :=
    defect_zero Ω hΩ w (fun t => κ k • t)
      (fun t => (secondAxis (ha (κ k,t))).1) (hinv k) (hi k) _
  rw [cocycle Ω ha w,cocycle Ω ha w,← map_inv,h₀,h₀,zero_add,add_zero]

end Moment
end NonlinearBKNMorphism.Polarized.Principal
