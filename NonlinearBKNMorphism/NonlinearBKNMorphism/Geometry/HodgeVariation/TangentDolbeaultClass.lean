import NonlinearBKNMorphism.Geometry.HodgeVariation.TangentDiskPrimitives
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

variable [T2Space X]

theorem cochain_ext {u v : D.tangentAtlas.Cochains}
    (h : ∀ i j z, z ∈ D.overlap i j →
      D.tangentAtlas.get i j z u = D.tangentAtlas.get i j z v) : u = v := by
  funext p
  rcases p with ⟨i,j⟩
  apply ContinuousMap.ext
  intro z
  have he := h i j z z.property
  rw [D.tangentAtlas.get_mem i j z.property,D.tangentAtlas.get_mem i j z.property] at he
  exact he

def cocycle {a : ↥D.forms} {U : ι → C(↥Disk,ℂ)} (hu : D.Primitive a U) :
    ↥D.tangentAtlas.cocycles := ⟨D.difference U,D.primitive_difference hu⟩

def project : ↥D.tangentAtlas.cocycles →ₗ[ℂ] D.tangentAtlas.H1 :=
  (LinearMap.range D.tangentAtlas.delta.toLinearMap).mkQ

omit [T2Space X] [Fintype ι] in
theorem potential_add (a b : ↥D.forms) (i : ι) :
    D.potential (a+b) i = D.potential a i + D.potential b i := by
  have h : D.data (a+b) i = D.data a i + D.data b i := by
    apply ContinuousMap.ext
    intro z
    change D.localForm (a.val+b.val) i z = D.localForm a.val i z + D.localForm b.val i z
    simp [localForm,mul_add]
  unfold potential
  rw [h,map_add]

theorem cocycle_add (a b : ↥D.forms) :
    D.cocycle (D.potential_is_primitive (a+b)) =
      D.cocycle (D.potential_is_primitive a) + D.cocycle (D.potential_is_primitive b) := by
  apply Subtype.ext
  funext p
  rcases p with ⟨i,j⟩
  apply ContinuousMap.ext
  intro z
  let t := D.tangentAtlas
  change D.potential (a+b) i (t.source i j z) -
    t.factor i j z * D.potential (a+b) j (t.target i j z) =
    (D.potential a i (t.source i j z) - t.factor i j z * D.potential a j (t.target i j z)) +
    (D.potential b i (t.source i j z) - t.factor i j z * D.potential b j (t.target i j z))
  simp only [D.potential_add,ContinuousMap.add_apply]
  ring

/-- The Dolbeault class, using bounded Cauchy potentials on all disks. -/
def classMap : ↥D.forms →+ D.tangentAtlas.H1 :=
  AddMonoidHom.mk' (fun a => D.project (D.cocycle (D.potential_is_primitive a)))
    (fun a b => by rw [D.cocycle_add,map_add])

omit [T2Space X] [Fintype ι] in
theorem primitive_difference_hol {a : ↥D.forms} {U V : ι → C(↥Disk,ℂ)}
    (hu : D.Primitive a U) (hv : D.Primitive a V) (i : ι) : U i - V i ∈ diskSpace := by
  apply holomorphic_on_disk
  intro z hz
  have hd := hol_difference ((hu.smooth i z hz).differentiableAt (by simp))
    ((hv.smooth i z hz).differentiableAt (by simp)) ((hu.deriv i z hz).trans (hv.deriv i z hz).symm)
  apply DifferentiableAt.differentiableWithinAt
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_ball.mem_nhds hz] with y hy
  let t : ↥Disk := ⟨y,ball_subset_closedBall hy⟩
  exact (extend_coe _ t).trans (congrArg₂ (· - ·) (extend_coe (U i) t).symm
    (extend_coe (V i) t).symm)

theorem class_eq {a : ↥D.forms} {U : ι → C(↥Disk,ℂ)}
    (hu : D.Primitive a U) : D.classMap a = D.project (D.cocycle hu) := by
  let V := D.potential a
  have hv := D.potential_is_primitive a
  let u : ι → DiskAlgebra := fun i => ⟨V i - U i,D.primitive_difference_hol hv hu i⟩
  change D.project (D.cocycle hv) = _
  rw [← sub_eq_zero,← map_sub]
  apply (Submodule.Quotient.mk_eq_zero (LinearMap.range D.tangentAtlas.delta.toLinearMap)).mpr
  refine ⟨u,Subtype.ext ?_⟩
  change D.tangentAtlas.coboundary u = D.difference V - D.difference U
  apply D.cochain_ext
  intro i j z hz
  rw [D.tangentAtlas.formula u i j hz,map_sub,D.difference_at _ hz,D.difference_at _ hz]
  have he (k : ι) (y : ℂ) (hy : y ∈ Disk) :
      eval y (u k) = extend (V k) y - extend (U k) y := by
    rw [eval_mem hy]
    exact congrArg₂ (· - ·) (extend_coe (V k) ⟨y,hy⟩).symm (extend_coe (U k) ⟨y,hy⟩).symm
  change eval z (u i) - D.g i j z * eval (D.w i j z) (u j) = _
  rw [he i z hz.1,he j _ (mem_closedBall_zero_iff.mpr (D.overlap_inner i j hz).le)]
  ring

end CurveDisks

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
