import NonlinearBKNMorphism.Geometry.Correspondence.CompactDirections
import NonlinearBKNMorphism.Geometry.Correspondence.MatrixPluriharmonic

/-!
# Translation of the harmonic equations

The original charts on the base and the centered sheets of the
suspension differ by a translation. Both the logarithmic derivative
and the two principal equations are unchanged by this recentering.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open NonlinearBKNMorphism.Coupling NonlinearBKNMorphism.Coupling.Associated
namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover

universe u
attribute [local instance] structureAction tensorAction realModel realTower realManifold
attribute [local instance] ReductiveGroup.MatrixModel.topology ReductiveGroup.MatrixModel.atlas

variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K)

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000


namespace MatrixMetric
open ReductiveGroup Global Hamiltonian Filter
attribute [local instance] groupTopology groupCharts topologicalGroup compactSpace
  lieGroup measurable borelSpace continuousAction smoothAction

variable {L} (m : MatrixMetric L)

attribute [local instance] cosetAction

local notation "G" => ReductiveGroup.Points (ReductiveOfKahlerType.G L)
local notation "E" => ambient L
local notation "B" => ComplexManifold.model (KahlerBase.S K)
local notation "Y" => ComplexManifold.carrier (ReductiveOfKahlerType.Y L)
local notation "V" => ComplexManifold.model (ReductiveOfKahlerType.Y L)
local notation "S" => ComplexManifold.carrier (KahlerBase.S K)


open PrincipalEquations GeometricData Axes

local notation "X" => CoverAtlas.Space (atlas K) L

theorem equations_shift {g : B → G} (o s : B)
    (hg : ∀ᶠ t in 𝓝 (o + s), ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,E) ∞ g t)
    (he : m.Equations g (o + s)) : m.Equations (fun t => g (o + t)) s := by
  let u : B → G := fun t => g (o + t)
  have ec (a : B) : (fun t => m.coefficient u t a) =ᶠ[𝓝 s]
      (fun t => m.coefficient g (o + t) a) := by
    have ho : ContinuousAt (fun t : B => o + t) s := continuousAt_const.add continuousAt_id
    filter_upwards [ho.eventually hg] with t ht
    rw [coefficient_apply,coefficient_apply]
    unfold dualForm u
    rw [gaugeForm_shift o t (ht.mdifferentiableAt (by simp))]
  have ed (a : B) : fderiv ℝ (fun t => m.coefficient u t a) s =
      fderiv ℝ (fun t => m.coefficient g t a) (o + s) := by
    refine (ec a).fderiv_eq.trans ?_
    exact fderiv_comp_add_left (f := fun t => m.coefficient g t a) o
  have eh (a : B) : higgs (m.coefficient u) a s = higgs (m.coefficient g) a (o + s) := by
    have h (b : B) : m.coefficient u s b = m.coefficient g (o + s) b := (ec b).eq_of_nhds
    have hu : m.coefficient u s = m.coefficient g (o + s) := LinearMap.ext h
    rw [higgs,higgs,hu]
  constructor
  · intro a b
    change commutator G (higgs (m.coefficient u) a s) (higgs (m.coefficient u) b s) = 0
    rw [eh,eh]
    exact he.1 a b
  · intro a
    change fderiv ℝ (fun t => m.coefficient u t a) s a +
      fderiv ℝ (fun t => m.coefficient u t (Complex.I • a)) s (Complex.I • a) = 0
    rw [ed,ed]
    exact he.2 a

end MatrixMetric
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
