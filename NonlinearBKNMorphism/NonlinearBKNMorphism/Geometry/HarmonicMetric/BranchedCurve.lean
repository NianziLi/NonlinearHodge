import NonlinearBKNMorphism.Geometry.HarmonicMetric.BranchedAtlas
import NonlinearBKNMorphism.Geometry.HarmonicMetric.BranchedFunction
import NonlinearBKNMorphism.Geometry.HarmonicMetric.BranchedLocal

/-!
# A compact Riemann surface ramified over the square elliptic curve

The equation w² = g(s) is imposed in the product of the square torus
and the projective line, with simple zero and pole divisors of g.
-/

noncomputable section
namespace NonlinearBKNMorphism.Branched
open Set Filter Examples DegreeChange
open scoped ContDiff Manifold Topology Examples.Square GraphDegree.Elliptic

local notation "J" => 𝓘(ℂ,ℂ)
set_option maxHeartbeats 900000

def squared : Sphere → Sphere :=
  OnePoint.rec (C := fun _ => Sphere) OnePoint.infty (fun z => ↑(z^2))

theorem squared_chart (e : OpenPartialHomeomorph Sphere ℂ)
    (he : e = affineChart ∨ e = inftyChart) (z : ℂ) :
    squared (e.symm z) = e.symm (z^2) := by
  rcases he with rfl | rfl
  · rfl
  · change squared (switchChart ↑z) = switchChart ↑(z^2)
    by_cases hz : z = 0
    · rw [hz,zero_pow (by decide : (2:ℕ) ≠ 0),switch_zero]
      rfl
    · rw [switch_coe hz,switch_coe (pow_ne_zero _ hz),← inv_pow]
      rfl

theorem sphere_target (e : OpenPartialHomeomorph Sphere ℂ)
    (he : e = affineChart ∨ e = inftyChart) (z : ℂ) : z ∈ e.target := by
  rcases he with rfl | rfl
  · exact mem_univ _
  · exact ⟨mem_univ _,mem_univ _⟩

theorem squared_value (e : OpenPartialHomeomorph Sphere ℂ)
    (he : e = affineChart ∨ e = inftyChart) (q : Sphere) (hq : q ∈ e.source) :
    squared q ∈ e.source ∧ e (squared q) = (e q)^2 := by
  have h := squared_chart e he (e q)
  rw [e.left_inv hq] at h
  rw [h]
  exact ⟨e.map_target (sphere_target e he _),e.right_inv (sphere_target e he _)⟩

theorem squared_continuous : Continuous squared := by
  rw [continuous_iff_continuousAt]
  intro q
  let e := chartAt ℂ q
  have h : e = affineChart ∨ e = inftyChart := chart_mem_atlas ℂ q
  have hq : q ∈ e.source := mem_chart_source _ _
  have hc : ContinuousAt (fun x => e.symm ((e x)^2)) q :=
    (e.symm.continuousAt (sphere_target e h _)).comp ((e.continuousAt hq).pow 2)
  apply hc.congr
  filter_upwards [e.open_source.eventually_mem hq] with p hp
  simpa only [e.left_inv hp] using (squared_chart e h (e p)).symm

theorem projection_smooth : ContMDiff J J ∞ Square.π := by
  intro z
  rw [contMDiffAt_iff_target]
  refine ⟨Square.covering.continuous.continuousAt,?_⟩
  let q := (Square.covering.surjective (Square.π z)).choose
  have h : Square.π z ∈ (Square.chart q).source := mem_chart_source ℂ (Square.π z)
  obtain ⟨c,hc⟩ := Square.chart_translation q z h
  exact (contMDiffAt_id.add contMDiffAt_const).congr_of_eventuallyEq hc

def meromorphicFunction : Square.Torus → Sphere := exists_function.choose

def points : Set (Square.Torus × Sphere) :=
  {q | squared q.2 = meromorphicFunction q.1}

abbrev Curve := ↥points

instance curveCompact : CompactSpace Curve := by
  let _ := Square.compact
  have h : Continuous meromorphicFunction := exists_function.choose_spec.1
  exact isCompact_iff_compactSpace.mp
    (isClosed_eq (squared_continuous.comp continuous_snd) (h.comp continuous_fst)).isCompact

instance curveHausdorff : T2Space Curve := by
  let _ : IsClosed (Square.lattice : Set ℂ) := AddSubgroup.isClosed_of_discreteTopology
  exact inferInstanceAs (T2Space ↥points)

instance curveSecondCountable : SecondCountableTopology Curve := by
  let _ := Square.compact
  let _ : SecondCountableTopology Sphere := ChartedSpace.secondCountable_of_sigmaCompact ℂ Sphere
  let _ : SecondCountableTopology Square.Torus :=
    ChartedSpace.secondCountable_of_sigmaCompact ℂ Square.Torus
  exact inferInstanceAs (SecondCountableTopology ↥points)

def b (x : Curve) : Square.Torus := x.val.1

def root (x : Curve) : Sphere := x.val.2

theorem equation (x : Curve) : squared (root x) = meromorphicFunction (b x) := x.property

theorem torus_symm (s : Square.Torus) : ⇑(chartAt ℂ s).symm = Square.π := Square.chart_symm _

theorem torus_right (s u : Square.Torus) (hu : u ∈ (chartAt ℂ s).source) :
    Square.π (chartAt ℂ s u) = u := Square.chart_right _ hu

theorem torus_left (s : Square.Torus) {z : ℂ} (hz : z ∈ (chartAt ℂ s).target) :
    chartAt ℂ s (Square.π z) = z := by
  rw [← torus_symm s]
  exact (chartAt ℂ s).right_inv hz

theorem coordinate_equation (x y : Curve) (h : root y ∈ (chartAt ℂ (root x)).source)
    (k : b y ∈ (chartAt ℂ (b x)).source) :
    (chartAt ℂ (root x) (root y))^2 =
      chartAt ℂ (root x) (meromorphicFunction (Square.π (chartAt ℂ (b x) (b y)))) := by
  rw [torus_right _ _ k,← equation y]
  exact (squared_value _ (chart_mem_atlas ℂ (root x)) _ h).2.symm

end NonlinearBKNMorphism.Branched
