import NonlinearBKNMorphism.Geometry.Correspondence.AxesProjection
import NonlinearBKNMorphism.Geometry.Correspondence.MixedPush
import NonlinearBKNMorphism.Geometry.Correspondence.CenteredIntegrability

/-!
# From adapted product charts to complex charts

The coordinate change is the product parametrization followed by the
complex chart. Its differential intertwines multiplication by i on
vertical vectors and on horizontal lifts separately.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian.HolomorphicAxes

open Coupling Sections LocalField TopologicalSpace Global
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators

universe u v w z j

variable {B V F : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {H : RealConnection B V P.f}
  {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
  {U : Opens (B × F)} {ι : Type j} {x : X}
  {m : FiberComoment B V P.f} (d : HolomorphicAxes H θ θbar m x U ι)
  (i : ι) {t : B × F} (ht : t ∈ U)

  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] (c : ComplexCoordinates.Chart (inducedJ P H).endomorphism E)

open ComplexCoordinates RotatedFields Filter
local notation "p₀" => d.coordinates.charts.p i
local notation "q₀" => (c.e ∘ p₀)
set_option maxHeartbeats 800000

include ht
omit [IsScalarTower ℝ ℂ E] in
theorem coord_derivative (hc : p₀ t ∈ c.e.source) (v : B × F) :
    fderiv ℝ q₀ t v =
      realD (B × V) E c.e (p₀ t) (D (B × F) (B × V) p₀ t v) := by
  have hu := (d.coordinates.charts.forward ht i).mdifferentiableAt (by simp)
  have he := (c.forward _ hc).mdifferentiableAt one_ne_zero
  rw [← realD_model,realD_comp _ he hu]
  rfl

omit [IsScalarTower ℝ ℂ E] in
theorem coord_inverse (hc : p₀ t ∈ c.e.source)
    (hs : ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,E) ∞ c.e c.e.source) :
    Coordinates q₀ t := by
  have hp := d.coordinates.charts.mem i ht
  have hpt := (p₀).map_source hp
  have hct := c.e.map_source hc
  have hr := (hs.contMDiffAt (c.e.open_source.mem_nhds hc)).comp t
    (d.coordinates.charts.forward ht i)
  refine ⟨(contMDiffAt_iff_contDiffAt.mp hr).of_le (by simp),?_⟩
  refine ⟨(p₀).symm ∘ c.e.symm,?_,?_,?_⟩
  · simp only [Function.comp_apply,c.e.left_inv hc,(p₀).left_inv hp]
  · have hu := (c.inverse _ hct).mdifferentiableAt one_ne_zero
    have hf := (d.coordinates.charts.inverse ht i).mdifferentiableAt (by simp)
    apply mdifferentiableAt_iff_differentiableAt.mp
    refine MDifferentiableAt.comp _ ?_ hu
    rwa [Function.comp_apply,c.e.left_inv hc]
  · have hq : ∀ᶠ y in 𝓝 (q₀ t), c.e.symm y ∈ (p₀).target := by
      apply (c.e.symm.continuousAt hct).eventually
      rw [c.e.left_inv hc]
      exact (p₀).open_target.eventually_mem hpt
    filter_upwards [hq,c.e.open_target.eventually_mem hct] with y hy he
    simp only [Function.comp_apply,(p₀).right_inv hy,c.e.right_inv he,id_eq]

omit [IsScalarTower ℝ ℂ E] in
theorem compatible (hc : p₀ t ∈ c.e.source)
    (hs : ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,E) ∞ c.e c.e.source) :
    d.pair.Compatible i q₀ t := by
  have hn : ∀ᶠ z in 𝓝 t, p₀ z ∈ c.e.source :=
    ((p₀).continuousAt (d.coordinates.charts.mem i ht)).eventually (c.e.open_source.eventually_mem hc)
  refine ⟨d.coord_inverse i ht c hc hs,?_,?_⟩
  · intro a
    filter_upwards [hn,U.isOpen.eventually_mem ht] with y hy hy'
    unfold push CoordinatePair.horField CoordinatePair.overField
    rw [d.coord_derivative i hy' c hy,d.coord_derivative i hy' c hy,
      d.push_lift_I i hy' a]
    exact c.cr _ hy _
  · intro w
    filter_upwards [hn,U.isOpen.eventually_mem ht] with y hy hy'
    rw [d.coord_derivative i hy' c hy,d.coord_derivative i hy' c hy,
      d.coordinates.hol i _ hy' w]
    exact c.cr _ hy _

omit [IsScalarTower ℝ ℂ E] in
theorem push_field (hc : p₀ t ∈ c.e.source) (b : B) :
    push q₀ (d.pair.verField i b) =ᶠ[𝓝 t]
      c.field ((realHiggs P θ).contraction (P.f x) b) ∘ q₀ := by
  have hn : ∀ᶠ z in 𝓝 t, p₀ z ∈ c.e.source :=
    ((p₀).continuousAt (d.coordinates.charts.mem i ht)).eventually (c.e.open_source.eventually_mem hc)
  let _ : IsManifold 𝓘(ℝ,B) ∞ S := realBaseSmooth B S
  have e : axisCoord (P.f x) b = b :=
    DFunLike.congr_fun (mfderiv_extChartAt_self (I := 𝓘(ℝ,B)) (x := P.f x)) b
  filter_upwards [hn,U.isOpen.eventually_mem ht] with y hy hy'
  unfold push CoordinatePair.verField CoordinatePair.overField
  rw [d.coord_derivative i hy' c hy,d.push_theta i hy' b,e]
  simp only [Function.comp_apply,Chart.field,c.e.left_inv hy]
  rfl

omit ht

theorem centered_field {y : E} (hy : y ∈ c.e.target) (hx : c.e.symm y = x)
    (hs : ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,E) ∞ c.e c.e.source)
    (h : d.pair.Harmonic) :
    (∀ b, DifferentiableAt ℂ (c.field ((realHiggs P θ).contraction (P.f x) b)) y) ∧
    (∀ a b, VectorField.lieBracket ℂ (c.field ((realHiggs P θ).contraction (P.f x) a))
      (c.field ((realHiggs P θ).contraction (P.f x) b)) y = 0) := by
  let j := d.coordinates.index
  let u := d.coordinates.point
  have hu : u ∈ U := d.coordinates.mem
  have e : d.coordinates.charts.p j u = c.e.symm y := d.coordinates.at_center.trans hx.symm
  have hc : d.coordinates.charts.p j u ∈ c.e.source := e.symm ▸ c.e.map_target hy
  have r := d.compatible j hu c hc hs
  have he : (c.e ∘ d.coordinates.charts.p j) u = y := (congrArg c.e e).trans (c.e.right_inv hy)
  rw [← he]
  exact ⟨fun b => r.hol h hu b (d.push_field j hu c hc b),
    fun a b => r.commuting h hu a b (d.push_field j hu c hc a) (d.push_field j hu c hc b)⟩

variable {W : X → Opens (B × F)} {J : X → Type j}

/-- The operator equations imply integrability in any smooth atlas
for the induced complex structure. -/
theorem integrable (A : (x : X) → HolomorphicAxes H θ θbar m x (W x) (J x))
    (h : ∀ x, (A x).pair.Harmonic)
    (C : Cover (inducedJ P H).endomorphism E) (hs : C.Smooth) :
    (realHiggs P θ).Integrable C := by
  apply HiggsTensor.Centered.integrable
  constructor
  · intro k y hy
    exact ((A _).centered_field (C.atPoint k) hy rfl (hs k) (h _)).1
  · intro k y hy
    exact ((A _).centered_field (C.atPoint k) hy rfl (hs k) (h _)).2

end NonlinearBKNMorphism.Graphs.Hamiltonian.HolomorphicAxes
