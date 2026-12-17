import ComplexFiberBundle.Geometry.HodgeVariation.TangentDiskSystem

noncomputable section
open Filter Topology Set Metric
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
open SurfaceMarking
set_option maxHeartbeats 2400000

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {ι : Type*}

/-- Transition functions of a holomorphic line bundle. The local coefficients
of a section satisfy sᵢ = gᵢⱼ sⱼ on overlaps. -/
structure HolLine (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] (ι : Type*) where
  U : ι → Set X
  op : ∀ i, IsOpen (U i)
  cover : ∀ x, ∃ i, x ∈ U i
  g : ι → ι → X → ℂ
  nonzero : ∀ i j x, x ∈ U i → x ∈ U j → g i j x ≠ 0
  cocycle : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → g i j x * g j k x = g i k x
  hol : ∀ i j x, x ∈ U i → x ∈ U j →
    AnalyticAt ℂ (g i j ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)

namespace HolLine

variable (B : HolLine X ι)

/-- A nonzero meromorphic section with divisor n. At a genuine zero
or pole, its chosen value at the singular point is immaterial. -/
def Section (n : X → ℤ) (f : ι → X → ℂ) : Prop :=
  (∀ i j x, x ∈ B.U i → x ∈ B.U j → f i x = B.g i j x * f j x) ∧
  ∀ i x, x ∈ B.U i → ∃ h : ℂ → ℂ,
    AnalyticAt ℂ h (chartAt ℂ x x) ∧ h (chartAt ℂ x x) ≠ 0 ∧
    ∀ᶠ z in 𝓝 (chartAt ℂ x x), z ≠ chartAt ℂ x x ∨ n x = 0 →
      f i ((chartAt ℂ x).symm z) = (z - chartAt ℂ x x) ^ n x * h z

theorem g_self (i : ι) {x : X} (hx : x ∈ B.U i) : B.g i i x = 1 :=
  mul_left_cancel₀ (B.nonzero i i x hx hx)
    ((B.cocycle i i i x hx hx hx).trans (mul_one _).symm)

theorem g_in_disk (e : LargeCoordinate X) (i j : ι) {z : ℂ} (hz : z ∈ e.e.target)
    (hi : e.e.symm z ∈ B.U i) (hj : e.e.symm z ∈ B.U j) :
    AnalyticAt ℂ (B.g i j ∘ e.e.symm) z := by
  let x := e.e.symm z
  let v := chartAt ℂ x
  have hx : x ∈ v.source := mem_chart_source ℂ x
  have he := e.inverse x (e.e.map_target hz)
  change AnalyticAt ℂ (v ∘ e.e.symm) (e.e (e.e.symm z)) at he
  rw [e.e.right_inv hz] at he
  apply ((B.hol i j x hi hj).comp (f := v ∘ e.e.symm) he).congr
  filter_upwards [(e.e.continuousAt_symm hz).eventually (v.open_source.mem_nhds hx)] with w hw
  exact congrArg (B.g i j) (v.left_inv hw)

end HolLine
end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
