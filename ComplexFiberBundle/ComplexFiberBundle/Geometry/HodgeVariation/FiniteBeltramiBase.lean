import ComplexFiberBundle.Geometry.HodgeVariation.OppositeBaseHarmonicAverage
import ComplexFiberBundle.Geometry.HodgeVariation.DiskQuotient

noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
open NonlinearHodge.PaperGeometry.LocalDolbeault
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
namespace ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open SurfaceMarking SurfaceMarking.CurveTensor DiskParametrix
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] (j : CurveAtlas X ι)

namespace BaseDisk

abbrev pick (x : X) := (j.cover x).choose

abbrev model : ChartedSpace ℂ X where
  atlas := range j.e
  chartAt := fun x => j.e (pick j x)
  mem_chart_source := fun x => (j.cover x).choose_spec
  chart_mem_atlas := fun x => ⟨pick j x,rfl⟩

theorem analytic (i k : ι) (x : X) (hi : x ∈ (j.e i).source) (hk : x ∈ (j.e k).source) :
    AnalyticAt ℂ (j.e k ∘ (j.e i).symm) (j.e i x) := by
  let V := (j.e i).target ∩ (j.e i).symm ⁻¹' (j.e k).source
  have ho : IsOpen V := (j.e i).symm.isOpen_inter_preimage (j.e k).open_source
  have hz : j.e i x ∈ V := by
    refine ⟨(j.e i).map_source hi,?_⟩
    change (j.e i).symm (j.e i x) ∈ (j.e k).source
    rwa [(j.e i).left_inv hi]
  refine DifferentiableOn.analyticOnNhd ?_ ho _ hz
  intro z h
  have hd := j.compatible i k _ ((j.e i).map_target h.1) h.2
  rw [(j.e i).right_inv h.1] at hd
  exact hd.differentiableWithinAt

theorem complex : let _ := model j; ComplexAtlas X := by
  intro _ i k x hi hk
  exact analytic j (pick j i) (pick j k) x hi hk

theorem regular (i : ι) : let _ := model j; Regular (j.e i) := by
  intro _ x hx
  have h := (j.cover x).choose_spec
  exact ⟨analytic j i (pick j x) x hx h,analytic j (pick j x) i x h hx⟩

def point (a : baseForms j) (x : X) : ℂ := a.val (pick j x) (j.e (pick j x) x)

theorem expression (a : baseForms j) (i : ι) {x : X} (hx : x ∈ (j.e i).source) :
    let _ := model j
    component (j.e i) 1 (point j a) (j.e i x) = a.val i (j.e i x) := by
  intro _
  obtain ⟨m,hm⟩ := a.property
  let k := pick j x
  have hk : x ∈ (j.e k).source := (j.cover x).choose_spec
  have he := m.law i k x hx hk
  let J := jac (j.e i) (j.e k) x
  have hn : J ≠ 0 := factor_ne (regular j i) hx
  change J * m.v i (j.e i x) = star J * m.v k (j.e k x) at he
  rw [component_at hx]
  change (J ^ (-1 : ℤ) * star J ^ (1 : ℕ)) * a.val k (j.e k x) = _
  rw [hm,zpow_neg_one,pow_one,mul_assoc,← he,inv_mul_cancel_left₀ hn]

def tensor : let _ := model j; ↥(baseForms j) →ₗ[ℂ] ↥(forms X (-1) 1) := by
  let _ := model j
  refine ⟨⟨fun a => ⟨point j a,?_⟩,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  intro i x hx
  have hh := component_eq i 1 (point j a)
  rw [Nat.cast_one] at hh
  rw [← hh]
  obtain ⟨m,hm⟩ := a.property
  have h : ContDiffAt ℝ ∞ (a.val (pick j i)) (chartAt ℂ i x) := by
    rw [hm]
    exact m.smooth _ _ ((chartAt ℂ i).map_source hx)
  apply h.congr_of_eventuallyEq
  filter_upwards [(chartAt ℂ i).open_target.mem_nhds ((chartAt ℂ i).map_source hx)] with z hz
  have e := expression j a (pick j i) ((chartAt ℂ i).map_target hz)
  rw [show j.e (pick j i) ((chartAt ℂ i).symm z) = z from (chartAt ℂ i).right_inv hz] at e
  exact e

def field : let _ := model j; ↥(forms X (-1) 0) → TangentField j := by
  intro _ f
  refine ⟨fun i => component (j.e i) 0 f.val,?_,?_⟩
  · intro i z hz
    have h := in_chart (complex j) (regular j i) (q := 0) f ((j.e i).map_target hz)
    rwa [(j.e i).right_inv hz] at h
  · intro i k x hi hk
    have h := component_move (regular j k) (regular j i) hk hi 0 f.val
    rw [pow_zero,mul_one] at h
    exact h.symm

private theorem scalar {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    ScalarBar f z (dbar f z 1) := by
  refine ⟨fderiv ℝ f z,hf.hasFDerivAt,?_⟩
  rw [dbar,antiPart_apply]
  simp only [smul_eq_mul,mul_one]
  have e (a b : ℂ) : b = Complex.I * (a - 2 * ((2 : ℂ)⁻¹ * (a + Complex.I * b))) := by
    calc
      b = -(Complex.I * Complex.I) * b := by
        rw [Complex.I_mul_I, neg_neg, one_mul]
      _ = _ := by ring
  exact e _ _

theorem is_exact (a : baseForms j) :
    let _ := model j
    tensor j a ∈ LinearMap.range (delta (complex j) (-1)) → a ∈ baseChanges j := by
  rintro _ ⟨f,hf⟩
  refine ⟨field j f,?_⟩
  intro i z hz
  have he := in_chart_deriv (complex j) (regular j i) f ((j.e i).map_target hz)
  rw [hf,show (tensor j a).val = point j a from rfl,expression j a i ((j.e i).map_target hz),
    (j.e i).right_inv hz] at he
  rw [← he]
  exact scalar (((field j f).smooth i z hz).differentiableAt (by simp))

end BaseDisk

/-- On a compact Hausdorff curve, all smooth Beltrami differentials
modulo infinitesimal coordinate changes form a finite dimensional space. -/
theorem finite_base [CompactSpace X] [T2Space X] : FiniteDimensional ℂ (BaseTangent j) := by
  let _ := BaseDisk.model j
  let h := BaseDisk.complex j
  obtain ⟨n,D,_,hf,_⟩ := tangent_disk_system h
  let L := (CurveTensor.classOf D h).comp (BaseDisk.tensor j)
  have hk : L.ker ≤ baseChanges j := fun a ha =>
    BaseDisk.is_exact j a (classOf_kernel D h _ ha)
  let _ : FiniteDimensional ℂ (↥(baseForms j) ⧸ L.ker) :=
    FiniteDimensional.of_injective L.quotKerEquivRange.toLinearMap
      L.quotKerEquivRange.injective
  let p := Submodule.mapQ L.ker (baseChanges j) (LinearMap.id : ↥(baseForms j) →ₗ[ℂ] _) hk
  refine FiniteDimensional.of_surjective p ?_
  intro z
  obtain ⟨x,rfl⟩ := (baseChanges j).mkQ_surjective z
  exact ⟨L.ker.mkQ x,rfl⟩

end ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
end
