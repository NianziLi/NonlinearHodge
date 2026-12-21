import NonlinearBKNMorphism.Geometry.HodgeVariation.DiskComponents

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
open NonlinearHodge.PaperGeometry.LocalDolbeault
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.CurveTensor
open DiskParametrix
set_option maxHeartbeats 2400000
variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.CauchyTransform
variable {ι : Type} [Fintype ι] (D : CurveDisks X ι)


variable [T2Space X]

theorem classOf_delta (h : ComplexAtlas X) (f : ↥(forms X (-1) 0)) :
    classOf D h (delta h (-1) f) = 0 := by
  let U : ι → C(↥Disk,ℂ) := fun i =>
    ⟨fun z => component (D.e i) 0 f.val z,continuousOn_iff_continuous_domRestrict.mp
      fun z hz => (disk_smooth D h 0 f i (D.domain i hz)).continuousAt.continuousWithinAt⟩
  have hu (i : ι) (z : ℂ) (hz : z ∈ Disk) :
      extend (U i) z = component (D.e i) 0 f.val z := extend_coe _ ⟨z,hz⟩
  have hv (i : ι) (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) :
      extend (U i) =ᶠ[𝓝 z] component (D.e i) 0 f.val := by
    filter_upwards [isOpen_ball.mem_nhds hz] with t ht
    exact hu i t (ball_subset_closedBall ht)
  have hp : D.Primitive (diskForm D h (delta h (-1) f)) U := by
    constructor
    · exact fun i z hz => (disk_smooth D h 0 f i (D.domain i
        (ball_subset_closedBall hz))).congr_of_eventuallyEq (hv i z hz)
    · intro i z hz
      have ht := D.domain i (ball_subset_closedBall hz)
      have he := in_chart_deriv h (disk_regular D i) f ((D.e i).map_target ht)
      rw [(D.e i).right_inv ht] at he
      rw [dbar_congr_germ (hv i z hz),he]
      exact (onDisks_at D ht _).symm
  have he : D.cocycle hp = 0 := by
    apply Subtype.ext
    change D.difference U = 0
    apply D.cochain_ext
    intro i j z hz
    have ht := D.domain i hz.1
    have hw := ball_subset_closedBall (mem_ball_zero_iff.mpr (D.overlap_inner i j hz))
    rw [D.difference_at _ hz,map_zero,hu i z hz.1,hu j _ hw,sub_eq_zero]
    have eq := component_move (disk_regular D i) (disk_regular D j)
      ((D.e i).map_target ht) hz.2.1 0 f.val
    rw [(D.e i).right_inv ht,pow_zero,mul_one] at eq
    exact eq
  change D.classMap (diskForm D h (delta h (-1) f)) = 0
  rw [D.class_eq hp,he,map_zero]

theorem classOf_kernel (h : ComplexAtlas X) (f : ↥(forms X (-1) 1))
    (hf : classOf D h f = 0) : f ∈ LinearMap.range (delta h (-1)) := by
  let a := diskForm D h f
  let U := D.potential a
  have hp := D.potential_is_primitive a
  obtain ⟨u,hu⟩ := (Submodule.Quotient.mk_eq_zero
    (LinearMap.range D.tangentAtlas.delta.toLinearMap)).mp
      (show D.project (D.cocycle hp) = 0 from hf)
  let V (i : ι) := fun z => extend (U i) z - eval z (u i)
  have hv (i : ι) (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) :
      ContDiffAt ℝ ∞ (V i) z ∧ dbar (V i) z 1 = D.localForm a.val i z := by
    have ht := hp.smooth i z hz
    have ha := (disk_hol (u i)).analyticOnNhd isOpen_ball z hz
    refine ⟨ht.sub (ha.contDiffAt.restrict_scalars ℝ),?_⟩
    rw [show dbar (V i) z = dbar (extend (U i)) z from
      dbar_sub_holomorphic (ht.differentiableAt (by simp)) ha.differentiableAt]
    exact hp.deriv i z hz
  obtain ⟨g,hg⟩ := onDisks_surj D 0 (fun x => V (D.index x) (D.e (D.index x) x))
  have eq (i : ι) (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) :
      component (D.e i) 0 g z = V i z := by
    let x := (D.e i).symm z
    let j := D.index x
    have ht := D.domain i (ball_subset_closedBall hz)
    have hx : x ∈ (D.e i).source := (D.e i).map_target ht
    have hy : x ∈ (D.e j).source := (D.center x).1
    have hz' : z ∈ D.overlap i j := interior_subset (D.center_overlap i hz)
    have he := component_move (disk_regular D i) (disk_regular D j) hx hy 0 g
    rw [show D.e i x = z from (D.e i).right_inv ht,pow_zero,mul_one,
      show component (D.e j) 0 g (D.e j x) = V j (D.e j x) from congrFun hg x] at he
    have hd : D.tangentAtlas.coboundary u = D.difference U := congrArg Subtype.val hu
    have hm := D.tangentAtlas.formula u i j hz'
    rw [hd,D.difference_at _ hz'] at hm
    change extend (U i) z - D.frame i j x * extend (U j) (D.e j x) =
      eval z (u i) - D.frame i j x * eval (D.e j x) (u j) at hm
    rw [he]
    change D.frame i j x * (extend (U j) (D.e j x) - eval (D.e j x) (u j)) =
      extend (U i) z - eval z (u i)
    linear_combination -hm
  have he (i : ι) (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) :
      component (D.e i) 0 g =ᶠ[𝓝 z] V i := by
    filter_upwards [isOpen_ball.mem_nhds hz] with t ht
    exact eq i t ht
  have hm : g ∈ forms X (-1) 0 := smooth_of_disk D h (q := 0)
    (fun i z hz => (hv i z hz).1.congr_of_eventuallyEq (he i z hz))
  refine ⟨⟨g,hm⟩,Subtype.ext (onDisks_inj D 1 ?_)⟩
  funext x
  let i := D.index x
  have hx : x ∈ (D.e i).source := (D.center x).1
  have hz : D.e i x ∈ ball (0:ℂ) 1 := (D.larger x).2
  unfold onDisks
  rw [← in_chart_deriv h (disk_regular D i) ⟨g,hm⟩ hx,dbar_congr_germ (he i _ hz),
    (hv i _ hz).2]
  exact (onDisks_at D ((D.e i).map_source hx) f.val).trans rfl

def diskEquiv (h : ComplexAtlas X) :
    (↥(forms X (-1) 1) ⧸ LinearMap.range (delta h (-1))) ≃ₗ[ℂ] D.tangentAtlas.H1 := by
  have e : LinearMap.range (delta h (-1)) = (classOf D h).ker := by
    ext f
    constructor
    · rintro ⟨v,rfl⟩
      exact classOf_delta D h v
    · exact classOf_kernel D h f
  exact (Submodule.quotEquivOfEq _ _ e).trans
    ((classOf D h).quotKerEquivOfSurjective (classOf_surj D h))

theorem disk_finrank_eq (h : ComplexAtlas X) {κ : Type} [Fintype κ] (D' : CurveDisks X κ) :
    Module.finrank ℂ D.tangentAtlas.H1 = Module.finrank ℂ D'.tangentAtlas.H1 :=
  ((diskEquiv D h).symm.trans (diskEquiv D' h)).finrank_eq


end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.CurveTensor
end
