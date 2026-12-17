import ComplexFiberBundle.Geometry.Mabuchi.AlbaneseVelocity
import ComplexFiberBundle.Geometry.Mabuchi.AlbaneseEvaluation
import ComplexFiberBundle.Geometry.Mabuchi.OrbitAnalyticAtlas
import ComplexFiberBundle.Geometry.Mabuchi.SubgroupLieAtlas
import ComplexFiberBundle.Geometry.Mabuchi.AlbaneseMotions

noncomputable section
open Set Filter Topology TopologicalSpace ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Algebra.LieGroups.RealCenter
open NzLean.RelativelyKahlerFibrations.Lemma426
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
open ComplexFiberBundle.Geometry.Mabuchi.Orbit
namespace ComplexFiberBundle.Geometry.Mabuchi.Albanese

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace T]

local notation "Z" => Coord n

namespace AlbaneseMap
variable (a : AlbaneseMap n Y V T)

variable [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]

/-- The actual identity component of automorphisms preserving an Albanese
map is a complex Lie group in the compact-open topology. This constructs
the action used in the orbit and suspension theorems. -/
theorem kernelPresentation :
    letI := actionTopology (evalGroup a.kernel)
    ∃ (G : ComplexManifold.{0}) (_ : Group G.carrier)
      (_ : LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier) (B : KernelGroup a G)
      (e : G.carrier ≃* a.kernel),
      IsHomeomorph e ∧ ∀ g, B.act g = (e g).val := by
  let : IsManifold 𝓘(ℂ,Coord n) ⊤ Y := analyticAtlas n Y
  let : SecondCountableTopology Y := ChartedSpace.secondCountable_of_sigmaCompact (Coord n) Y
  let := actionTopology (evalGroup a.kernel)
  let := (subgroupTopology.{0} a.kernel).2.1
  let := (subgroupTopology.{0} a.kernel).2.2.1
  obtain ⟨d,c,hG,h⟩ := subgroupLieAtlas a.kernel a.vertical a.vertical_of_velocity
    (fun d W hw => albaneseMotions a a.kernel (fun _ => a.mem_kernel.mpr) d W
      (fun i => (a.mem_vertical _).mp (hw i)))
  let := c
  let := hG
  let G : ComplexManifold.{0} := { carrier := a.kernel, model := Fin d → ℂ }
  let : Group G.carrier := inferInstanceAs (Group a.kernel)
  let : LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier := hG
  let e : G.carrier ≃* a.kernel := MulEquiv.refl _
  have he : IsHomeomorph e := (Homeomorph.refl _).isHomeomorph
  exact ⟨G,inferInstance,inferInstance,a.kernelOfEvaluation (G := G) e he h,
    e,he,fun _ => rfl⟩

end AlbaneseMap
end ComplexFiberBundle.Geometry.Mabuchi.Albanese
end
