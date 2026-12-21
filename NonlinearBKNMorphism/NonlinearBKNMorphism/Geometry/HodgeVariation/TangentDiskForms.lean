import NonlinearBKNMorphism.Geometry.HodgeVariation.SmoothDiskCorrection
import NonlinearBKNMorphism.Geometry.HodgeVariation.TangentDiskParameters
import NonlinearBKNMorphism.Cohomology.Dolbeault.DolbeaultKernelCriterion
import NonlinearBKNMorphism.Geometry.PeriodMaps.DiskAlgebraEstimate

noncomputable section
open Filter Topology Set Metric MeasureTheory
open scoped ContDiff Convolution
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.CauchyTransform
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix

open LocalDolbeault
set_option maxHeartbeats 2400000


variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {ι : Type} [Fintype ι]

namespace CurveDisks
variable (D : CurveDisks X ι)

/-- The factor for a tangent valued (0,1) form. -/
def twist (i j : ι) (x : X) := D.frame i j x * star (D.frame j i x)

def localForm (a : X → ℂ) (i : ι) (z : ℂ) :=
  let x := (D.e i).symm z
  D.twist i (D.index x) x * a x

omit [Fintype ι] in
theorem twist_comp (i j k : ι) {x : X} (hi : x ∈ (D.e i).source)
    (hj : x ∈ (D.e j).source) (hk : x ∈ (D.e k).source) :
    D.twist i j x * D.twist j k x = D.twist i k x := by
  unfold twist
  rw [← D.frame_comp i j k hi hj hk,← D.frame_comp k j i hk hj hi,star_mul]
  ring

omit [Fintype ι] in
theorem express (a : X → ℂ) {i j : ι} {z : ℂ}
    (hi : z ∈ (D.e i).target) (hj : (D.e i).symm z ∈ (D.e j).source) :
    D.localForm a i z = D.twist i j ((D.e i).symm z) * D.localForm a j (D.w i j z) := by
  have he : (D.e j).symm (D.w i j z) = (D.e i).symm z := (D.e j).left_inv hj
  simp only [localForm,he]
  rw [← mul_assoc,D.twist_comp _ _ _ ((D.e i).map_target hi) hj (D.center _).1]

omit [Fintype ι] in
theorem jacobian {i j : ι} {z : ℂ} (hi : z ∈ (D.e i).target) :
    D.twist i j ((D.e i).symm z) = D.g i j z * star (deriv (D.w i j) z) := by
  unfold twist g frame
  rw [(D.e i).right_inv hi]

omit [Fintype ι] in
theorem form_change (a : X → ℂ) {i j : ι} {z : ℂ}
    (hz : z ∈ D.overlap i j) :
    D.localForm a i z = D.g i j z * star (deriv (D.w i j) z) *
      D.localForm a j (D.w i j z) := by
  rw [D.express a (D.domain i hz.1) (show (D.e i).symm z ∈ (D.e j).source from hz.2.1),
    D.jacobian (D.domain i hz.1)]

omit [Fintype ι] in
theorem regular_form {a : X → ℂ} {i : ι} {z : ℂ} (hi : z ∈ (D.e i).target)
    (h : ∀ j w, w ∈ ball (0:ℂ) 1 → ContDiffAt ℝ ∞ (D.localForm a j) w) :
    ContDiffAt ℝ ∞ (D.localForm a i) z := by
  let x := (D.e i).symm z
  let j := D.index x
  have hx : x ∈ (D.e i).source := (D.e i).map_target hi
  have hj : x ∈ (D.e j).source := (D.center x).1
  have hw := D.analytic i j hx hj
  rw [show D.e i x = z from (D.e i).right_inv hi] at hw
  have hg : AnalyticAt ℂ (D.g i j) z :=
    (D.analytic j i hj hx).deriv.comp (f := D.w i j) hw
  have hk : ContDiffAt ℝ ∞ (D.localForm a j) (D.w i j z) := h j _ (D.larger x).2
  have hp : ContDiffAt ℝ ∞ (fun t => D.g i j t * star (deriv (D.w i j) t)) z :=
    (hg.contDiffAt.restrict_scalars ℝ).mul
      (Complex.conjCLE.contDiff.contDiffAt.comp z (hw.deriv.contDiffAt.restrict_scalars ℝ))
  apply (hp.mul (hk.comp z (hw.contDiffAt.restrict_scalars ℝ))).congr_of_eventuallyEq
  filter_upwards [(D.e i).open_target.mem_nhds hi,
    ((D.e i).continuousAt_symm hi).preimage_mem_nhds ((D.e j).open_source.mem_nhds hj)]
      with t ht ht'
  exact (D.express a ht (show (D.e i).symm t ∈ (D.e j).source from ht')).trans
    (congrArg (· * D.localForm a j (D.w i j t)) (D.jacobian ht))

/-- Store coefficients in the pointwise preferred frame.
Regularity is required only after transfer to each actual chart. -/
def forms : AddSubgroup (X → ℂ) where
  carrier := {a | ∀ i z, z ∈ ball (0:ℂ) 1 → ContDiffAt ℝ ∞ (D.localForm a i) z}
  zero_mem' := by
    intro i z _
    rw [show D.localForm 0 i = fun _ => 0 from by funext; simp [localForm]]
    exact contDiffAt_const
  add_mem' := by
    intro a b ha hb i z hz
    rw [show D.localForm (a+b) i = fun t => D.localForm a i t + D.localForm b i t
      from by funext; simp [localForm,mul_add]]
    exact (ha i z hz).add (hb i z hz)
  neg_mem' := by
    intro a ha i z hz
    rw [show D.localForm (-a) i = fun t => -D.localForm a i t from by funext; simp [localForm]]
    exact (ha i z hz).neg

def data (a : ↥D.forms) (i : ι) : C(↥Disk,ℂ) :=
  ⟨fun z => D.localForm a.val i z,continuousOn_iff_continuous_domRestrict.mp
    fun _ hz => (D.regular_form (D.domain i hz) a.property).continuousAt.continuousWithinAt⟩

end CurveDisks

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
