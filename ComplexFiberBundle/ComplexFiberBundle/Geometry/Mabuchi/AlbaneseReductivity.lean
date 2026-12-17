import ComplexFiberBundle.Geometry.Mabuchi.AlbaneseLieSpan
import ComplexFiberBundle.Geometry.Mabuchi.AlbaneseImaginaryBound
import ComplexFiberBundle.Geometry.Mabuchi.PolarizedHarmonicTarget

noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Geometry.Mabuchi.Orbit

open ComplexFiberBundle.Algebra.LieGroups
open ComplexFiberBundle.Algebra.LieAlgebras
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.NonlinearHarmonicMetrics.Definition515
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

namespace ComplexFiberBundle.Geometry.Mabuchi.Albanese

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y] [MeasurableSpace Y]
  {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace T]

variable {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]
  {a : AlbaneseMap n Y V T}

/-- A complex Lie presentation of the identity component of the
Albanese kernel. Its image is specified as a subgroup of automorphisms,
without prescribing its infinitesimal image or a compact subgroup. -/
structure KernelGroup (a : AlbaneseMap n Y V T) (G : ComplexManifold.{0})
    [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier] where
  act : G.carrier → Bihol n Y
  one : ∀ y, (act 1).e y = y
  mul : ∀ g h y, (act (g*h)).e y = (act g).e ((act h).e y)
  cont : Continuous (fun p : G.carrier × Y => (act p.1).e p.2)
  embedding : Topology.IsEmbedding (fun g => underlyingMap (act g))
  regular : ∀ c d : Patch n Y, ∀ x ∈ c.dom, c.param x ∈ chartSet d →
    ContDiffAt ℂ ∞ (fun p : G.model × (Coord n) =>
      reader d ((act ((complexFrame G).pt p.1)).e (c.param p.2))) (0,x)
  image : ∀ f : Bihol n Y, a.InKernel f ↔ ∃ g, act g = f

namespace KernelGroup
variable (A : KernelGroup a G)

include A in
theorem connected : ConnectedSpace G.carrier := by
  have h (g : G.carrier) := (A.image _).mpr ⟨g,rfl⟩
  unfold AlbaneseMap.InKernel at h
  choose S hS hs hid hmem using h
  have he : range (fun g => underlyingMap (A.act g)) = ⋃ g, S g := by
    ext u
    constructor
    · rintro ⟨g,rfl⟩
      exact mem_iUnion.mpr ⟨g,hmem g⟩
    · intro hu
      obtain ⟨g,hg⟩ := mem_iUnion.mp hu
      obtain ⟨f,rfl⟩ := (hs g hg).1
      obtain ⟨w,rfl⟩ := (A.image f).mp ⟨S g,hS g,hs g,hid g,hg⟩
      exact mem_range_self w
  have hp : PreconnectedSpace G.carrier := by
    apply preconnectedSpace_iff_univ.mpr
    apply A.embedding.isInducing.isPreconnected_image.mp
    rw [Set.image_univ,he]
    exact isPreconnected_iUnion ⟨_,mem_iInter.mpr hid⟩ hS
  exact ⟨inferInstance⟩

variable [T2Space T]

theorem closed (f : Bihol n Y)
    (h : underlyingMap f ∈ closure (range (fun g => underlyingMap (A.act g)))) :
    ∃ g, (A.act g).e = f.e := by
  let : ConnectedSpace G.carrier := A.connected
  let S := range (fun g => underlyingMap (A.act g))
  have hs : IsPreconnected S := isPreconnected_range A.embedding.continuous
  have he (y : Y) : a.val (f.e y) = a.val y := by
    have hc : Continuous (fun u : C(Y,Y) => a.val (u y)) :=
      a.continuous.comp (show Continuous (fun u : C(Y,Y) => u y) by fun_prop)
    have hi : S ⊆ {u : C(Y,Y) | a.val (u y) = a.val y} := by
      rintro _ ⟨g,rfl⟩
      exact a.preserves ((A.image _).mpr ⟨g,rfl⟩) y
    exact closure_minimal hi (isClosed_eq hc continuous_const) h
  have hm : a.InKernel f := by
    refine ⟨insert (underlyingMap f) S, hs.subset_closure (Set.subset_insert _ _)
      (Set.insert_subset h subset_closure),?_,Set.mem_insert_of_mem _ ⟨1,ContinuousMap.ext A.one⟩,
      Set.mem_insert _ _⟩
    rintro _ (rfl|⟨g,rfl⟩)
    · exact ⟨⟨f,rfl⟩,he⟩
    · exact ⟨⟨A.act g,rfl⟩,a.preserves ((A.image _).mpr ⟨g,rfl⟩)⟩
  obtain ⟨g,rfl⟩ := (A.image f).mp hm
  exact ⟨g,rfl⟩

def action : Action n Y (complexFrame G) :=
  ⟨A.act,A.one,A.mul,A.cont,A.embedding,A.closed,A.regular⟩

end KernelGroup

variable [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]
  [CompactSpace Y] [ConnectedSpace Y] [T2Space Y] [T2Space T]

/-- For the Albanese kernel of a compact cscK manifold, the stabilizer of
the given form is its connected maximal compact subgroup and a compact
real form. Both definitions of reductivity used for the harmonic target
follow, with no integrality assumption on the Kähler class. -/
theorem albaneseReductivity (A : KernelGroup a G) {om : Forms n Y} (ho : Kahler om)
    (hc : ∃ r : ℝ, ∀ p : Patch n Y, ∀ x ∈ p.dom,
      ComplexFiberBundle.Geometry.KahlerFibrations.CscK.scalar (om p) x = r) :
    let K := stabilizer A.action om
    IsConnectedCompactForm G K ∧ IsComplexReductive G.model G.carrier ∧
      CompactRealFormVelocity G K := by
  let : ConnectedSpace G.carrier := A.connected
  let : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  have hA : PresentsKernel a A.action := A.image
  obtain ⟨c,hd,hol,di,ha⟩ := generalExponentialChart G.model G.carrier
  have hk := connectedCompactForm (G := G) c _ (stabilizer_compact A.action ho) hd hol di ha
    (stabilizerSpans A.action ho hA hc c hd hol)
    (albaneseImaginaryBound A.action ho (albanese_tangent A.action hA c hd hol) c hd hol ha)
  exact ⟨hk,intrinsicReductivity G hk.1,orbitCompactVelocity G _ hk.2.2.1⟩

end ComplexFiberBundle.Geometry.Mabuchi.Albanese
end
