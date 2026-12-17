import ComplexFiberBundle.Geometry.Mabuchi.OrbitAverageBound
import ComplexFiberBundle.Geometry.Mabuchi.MabuchiFiberIntegration
import ComplexFiberBundle.Geometry.Mabuchi.PotentialVolume
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold
namespace ComplexFiberBundle.Geometry.Mabuchi.OrbitMinimum
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open Orbit Orbit.LieChart InducedOrbit IntegralTransport PotentialConnection
open GeodesicTrace Equivariant VolumeComparison
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives

open private family_coeff_pos family_ratio family_ratio_chart family_volume_transport
  from ComplexFiberBundle.Geometry.Mabuchi.MabuchiFiberIntegration
variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y]

variable {Ω η : Forms n Y}

def volumeRatio (Ω η : Forms n Y) : Y → ℝ := family_ratio Ω η

omit [CompactSpace Y] [T2Space Y] in
theorem volumeRatio_chart (hΩ : Kahler Ω) (hη : Kahler η) (c : Patch n Y)
    {z : Coord n} (hz : z ∈ c.dom) :
    volumeRatio Ω η (c.param z) = volumeCoefficient (η c z) / volumeCoefficient (Ω c z) :=
  family_ratio_chart hη hΩ c hz

/-- The density is the intrinsic quotient of the two smooth volume forms. -/
theorem volumeRatio_volumeOf (hΩ : Kahler Ω) (hη : Kahler η) :
    SmoothPotential (n:=n) (volumeRatio Ω η) ∧ (∀ y, 0 < volumeRatio Ω η y) ∧
      RelativeDensity (volumeOf Ω) (volumeOf η) (volumeRatio Ω η) := by
  have hs : SmoothPotential (n:=n) (family_ratio Ω η) := by
    apply smoothFromPatches
    intro c z hz
    have ha := (hΩ.1 c).1.contDiffAt (c.openDom.mem_nhds hz)
    have hb := (hη.1 c).1.contDiffAt (c.openDom.mem_nhds hz)
    apply (((coeffSmooth _).comp z hb).div ((coeffSmooth _).comp z ha)
      (family_coeff_pos hΩ c hz).ne').congr_of_eventuallyEq
    filter_upwards [c.openDom.mem_nhds hz] with x hx
    exact family_ratio_chart hη hΩ c hx
  unfold volumeRatio
  refine ⟨hs,?_,hs.1,?_⟩
  · intro y
    obtain ⟨c,x,hx,rfl⟩ := Orbit.covered (n:=n) y
    rw [family_ratio_chart hη hΩ c hx]
    exact div_pos (family_coeff_pos hη c hx) (family_coeff_pos hΩ c hx)
  · intro u hu
    rw [volumeOf_eq_dV hη,volumeOf_eq_dV hΩ]
    exact family_volume_transport hη hΩ hu (hs.1.mul hu) (fun _ => rfl)

theorem volume_density (hΩ : Kahler Ω) (hη : Kahler η) :
    ∃ d : Y → ℝ, SmoothPotential (n:=n) d ∧ (∀ y, 0 < d y) ∧
      RelativeDensity (volumeOf Ω) (volumeOf η) d :=
  ⟨volumeRatio Ω η,volumeRatio_volumeOf hΩ hη⟩

theorem volumeRatio_spec (hΩ : Kahler Ω) (hη : Kahler η) :
    SmoothPotential (n:=n) (volumeRatio Ω η) ∧ (∀ y, 0 < volumeRatio Ω η y) ∧
      RelativeDensity (kahlerVolume Ω) (kahlerVolume η) (volumeRatio Ω η) := by
  simpa only [volumeOf_eq_dV hΩ,volumeOf_eq_dV hη,dV_eq_kahlerVolume hΩ,dV_eq_kahlerVolume hη]
    using volumeRatio_volumeOf hΩ hη

theorem kahler_density (hΩ : Kahler Ω) (hη : Kahler η) :
    ∃ d : Y → ℝ, SmoothPotential (n:=n) d ∧ (∀ y, 0 < d y) ∧
      RelativeDensity (kahlerVolume Ω) (kahlerVolume η) d := by
  simpa only [volumeOf_eq_dV hΩ,volumeOf_eq_dV hη,dV_eq_kahlerVolume hΩ,dV_eq_kahlerVolume hη]
    using volume_density hΩ hη

end ComplexFiberBundle.Geometry.Mabuchi.OrbitMinimum
end
