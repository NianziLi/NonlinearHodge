import NonlinearBKNMorphism.Geometry.HarmonicMetric.ChartCenter
import NonlinearBKNMorphism.Geometry.HarmonicMetric.ChartHermitian
import NonlinearBKNMorphism.Geometry.HarmonicMetric.UnitaryGauge

/-!
# Unitary coordinates along a smooth section

Ordinary adapted coordinates and a fiberwise Kähler metric suffice.
The resulting frame is isometric for the given metric on the actual
relative tangent. This construction precedes any choice of operators
and uses neither of the two section equations.
-/

noncomputable section
open Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections
open NonlinearBKNMorphism.Linearization NonlinearBKNMorphism.Linearization.Curved

namespace NonlinearBKNMorphism.HarmonicMetric

set_option maxHeartbeats 1000000

universe u v w z r
variable {B E : Type u} {X : Type v} {S : Type w} {Y : Type z} {ι : Type r}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {P : ComplexFiberBundleOver B E X S Y}
  {u : SmoothSection B E P.f}

local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)

open NzLean.RelativelyKahlerFibrations.Definition42
open NonlinearBKNMorphism.Bochner

namespace MetricChart

variable (C : ProductChart P E) (g : FiberwiseKahlerMetric P)

theorem back_frame {y : B × E} (hy : y ∈ C.c.target) (v : P.T10 (C.c.symm y)) :
    back C hy (C.frame (C.c.map_target hy) v) = realRepresentative _ v := by
  apply C.fiber_injective (C.c.map_target hy)
  rw [← graph10_representative _ v]
  rw [realRepresentative_graph10]
  refine (C.back_fiber hy _).trans ?_
  exact C.coordinate_graph (C.c.map_target hy) _

theorem pairing_frame {x : X} (hx : x ∈ C.c.source) (v w : P.T10 x) :
    (pairing C g (C.c x) (C.frame hx v) (C.frame hx w)).re =
      g.omegaRel.form x (realRepresentative x v) (P.J x (realRepresentative x w)) := by
  have aux (y : B × E) (hy : y ∈ C.c.target) (p : X) (hp : p ∈ C.c.source)
      (e : C.c.symm y = p) (a b : P.T10 p) :
      (pairing C g y (C.frame hp a) (C.frame hp b)).re =
        g.omegaRel.form p (realRepresentative _ a) (P.J _ (realRepresentative _ b)) := by
    subst p
    unfold pairing
    rw [omega_eq C g hy,back_complex C hy,back_frame,back_frame]
  exact aux _ (C.c.map_source hx) x hx (C.c.left_inv hx) v w

end MetricChart

/-- Unitarity concerns the actual vertical tangent bundle, independently
of the horizontal lift and the Higgs field. -/
def Centered.Unitary (C : Centered P u) (g : FiberwiseKahlerMetric P) : Prop :=
  ∀ s (hs : s ∈ C.base.source) (v w : P.T10 (u.map s)),
    (inner ℂ (C.product.frame (C.source _ hs) v) (C.product.frame (C.source _ hs) w)).re =
      g.omegaRel.form _ (realRepresentative _ v) (P.J _ (realRepresentative _ w))

namespace MovingChart

variable (C : Adapted (B := B) (V := E) P.f P.J) (u : SmoothSection B E P.f)
  (g : FiberwiseKahlerMetric P)

def graph (t : B) : B × E := (t,(product C).localGraph u t)

theorem graph_mem {t : B} (ht : t ∈ (base C u).target) :
    graph C u t ∈ C.total.target := by
  obtain ⟨s,hs,rfl⟩ := (base C u).surjOn ht
  exact (product C).in_target (s := s) (u := u) hs.2

theorem exists_unitary :
    ∃ F : Gauge (base C u).target E, (centered C u F).Unitary g := by
  let G := fun t => MetricChart.pairing (product C) g (graph C u t)
  have hG (t : B) (ht : t ∈ (base C u).target) : ∃ H : Graphs.Hermitian E
      (ContinuousLinearMap.lsmul ℝ ℂ (E := E) Complex.I).toLinearMap,
      ∀ a b, H.form a b = G t a b :=
    ⟨MetricChart.hermitian (product C) g (graph_mem C u ht), fun _ _ => rfl⟩
  have hs (a b : E) : ContDiffOn ℝ ∞ (fun t => G t a b) (base C u).target := by
    intro t ht
    have d : ContDiffAt ℝ ∞ (graph C u) t := contDiffAt_id.prodMk (graph_smooth C u t ht)
    exact ((MetricChart.pairing_smooth (product C) g (graph_mem C u ht) a b).comp _ d).contDiffWithinAt
  obtain ⟨F,hF,hf,hi⟩ := exists_unitaryGauge (base C u).open_target G hG hs
  let A : Gauge (base C u).target E := ⟨F,hf,hi⟩
  refine ⟨A,?_⟩
  intro s hs' v w
  have hv := frame C u A (source C u A s hs') v
  have hw := frame C u A (source C u A s hs') w
  rw [hv,hw]
  have h : graph C u ((base C u) s) = C.total (u.map s) :=
    (product C).point_eq (s := s) (u := u) hs'.2
  have e : (C.total (u.map s)).1 = base C u s :=
    (C.projection _ hs'.2).trans (congrArg C.base (u.right s))
  rw [e]
  have eq := hF _ ((base C u).map_source hs') ((product C).frame hs'.2 v)
    ((product C).frame hs'.2 w)
  unfold G at eq
  rw [h] at eq
  exact (congrArg Complex.re eq).trans (MetricChart.pairing_frame (product C) g hs'.2 v w)

end MovingChart

variable (u : SmoothSection B E P.f) (g : FiberwiseKahlerMetric P)

/-- The base cover may be taken to be precisely the restriction of
the original chart cover along the graph of the section. -/
theorem unitary_cover (c : ι → Adapted (B := B) (V := E) P.f P.J)
    (hc : ∀ s, ∃ i, u.map s ∈ (c i).total.source) :
    ∃ F : CenteredCover P u ι, (∀ i, (F.chart i).Unitary g) ∧
      ∀ i s, s ∈ (F.chart i).base.source ↔ u.map s ∈ (c i).total.source := by
  choose A hA using fun i => MovingChart.exists_unitary (c i) u g
  let F : CenteredCover P u ι := {
    chart := fun i => MovingChart.centered (c i) u (A i)
    cover := by
      intro s
      obtain ⟨i,hi⟩ := hc s
      exact ⟨i, MovingChart.base_mem (c i) u hi⟩ }
  exact ⟨F,hA,fun i _ => ⟨fun h => h.2, MovingChart.base_mem (c i) u⟩⟩

/-- It suffices to have ordinary adapted charts at the image points,
with no preferred coordinates on the section. -/
theorem exists_unitary_cover
    (hc : ∀ s, ∃ C : Adapted (B := B) (V := E) P.f P.J, u.map s ∈ C.total.source) :
    ∃ F : CenteredCover P u S, ∀ i, (F.chart i).Unitary g := by
  choose c h using hc
  obtain ⟨F,hF,_⟩ := unitary_cover u g c (fun s => ⟨s,h s⟩)
  exact ⟨F,hF⟩

variable {u g}

/-- The unitary hypothesis in the harmonic atlas follows for any
operators using the same relative Kähler metric. -/
theorem Centered.Unitary.data {C : Centered P u} (h : C.Unitary g)
    (A : AlmostConnection P) (D : QuotientDbar P) (θ : AlmostHiggsField P)
    (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
    (t : B) (ht : t ∈ C.base.target) (a b : E) :
    (C.data (Centered.kahlerOperators g A D θ θbar)).g t 0 a b = (inner ℂ a b).re := by
  obtain ⟨s,hs,rfl⟩ := C.base.surjOn ht
  obtain ⟨v,rfl⟩ := (C.product.frame (C.source s hs)).surjective a
  obtain ⟨w,rfl⟩ := (C.product.frame (C.source s hs)).surjective b
  rw [C.metric_frame hs]
  exact (h s hs v w).symm

end NonlinearBKNMorphism.HarmonicMetric
