import ComplexFiberBundle.Geometry.HodgeVariation.SliceRechart
import ComplexFiberBundle.Geometry.HodgeVariation.ProjectiveDiskTrial

noncomputable section

open Set Filter Topology
open scoped ContDiff Manifold

namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark
open MarkedAtlas
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

open NzLean.VariationNonabelianHodgeStructure
open DeRhamCharts DiskParametrix.Projective

set_option maxHeartbeats 2400000
variable {X S : Type*} [TopologicalSpace X] [TopologicalSpace S] {f : X → S}
  (A : SmoothProjectiveCurves f) (hn : ∀ t, Nonempty (CurveFiber f t))
  {s t : S}

abbrev disk (a : ↥(A.localChart s).charts) (t : S) :=
  Common.disc (A.localChart s) a.val 0 hn A.continuous t

theorem disk_apply (a : ↥(A.localChart s).charts) (x : CurveFiber f t) :
    real (disk A hn a t) x = a.val.k ((A.localChart s).j x.val) := by
  change coords (((A.localChart s).coordinates a.val x.val).2 - 0) = _
  rw [sub_zero]
  rfl

theorem disk_symm (a : ↥(A.localChart s).charts) {z : Plane}
    (hz : z ∈ (real (disk A hn a s)).target) :
    (A.localChart s).j (((real (disk A hn a s)).symm z).val) = a.val.g (0,z) := by
  let P := A.localChart s
  let u := real (disk A hn a s)
  let x := u.symm z
  have hk : a.val.k (P.j x.val) = z := (disk_apply A hn a x).symm.trans (u.right_inv hz)
  have hx : x.val ∈ SliceCoordinates.active P a.val := u.map_target hz
  have hr := hx.2.2
  rw [x.property,P.center,hk] at hr
  exact hr.symm

theorem disk_changes (a : ↥(A.localChart s).charts) (x : CurveFiber f t)
    (hx : x ∈ (disk A hn a t).source) :
    let _ := charts A hn t
    let u := real (chartAt ℂ x)
    let v := real (disk A hn a t)
    DirectAt (v ∘ u.symm) (u x) ∧ DirectAt (u ∘ v.symm) (v x) := by
  let _ := charts A hn t
  have he := mem_chart_source ℂ x
  have hf := disc_hol A hn t s (f x.val) a (sliceAt A x.val) 0
    (Common.center (curveCoordinates A) x.val) x hx he
  have hg := disc_hol A hn t (f x.val) s (sliceAt A x.val) a
    (Common.center (curveCoordinates A) x.val) 0 x he hx
  exact ⟨change_direct he hx hg hf,change_direct hx he hf hg⟩

/-- An actual marking with the radial coordinate formula preserves the
canonical real orientation in the holomorphic atlas of every fiber. -/
theorem fiber_mark (m : CurveFiber f s ≃ₜ CurveFiber f t)
    {r : ℝ} (T : ProductChart (A.localChart s).charts r)
    (ht : t ∈ (A.localChart s).neighborhood r)
    (hm : ∀ y, (A.localChart s).j (m y).val =
      T.F ((A.localChart s).e t,(A.localChart s).j y.val)) :
    let _ := charts A hn s
    let _ := charts A hn t
    let _ := smoothCharts (CurveFiber f s)
    DirectMark (orientation (atlas A hn s)) m := by
  let _ := charts A hn s
  let _ := charts A hn t
  apply direct_of_expression m (atlas A hn s)
  intro x
  let P := A.localChart s
  have hx : (0,P.j x.val) ∈ locus f P.e P.j :=
    ⟨x.val,by rw [x.property]; exact P.mem,by rw [x.property,P.center],rfl⟩
  obtain ⟨a,ha,h₁,h₂,hp⟩ := T.positive (P.e t) ht.2 _ hx
  let i : ↥P.charts := ⟨a,ha⟩
  let u := disk A hn i s
  let v := disk A hn i t
  have hu : x ∈ u.source := by
    change f x.val ∈ P.e.source ∧ a.Rep (P.e (f x.val)) (P.j x.val)
    rw [x.property,P.center]
    exact ⟨P.mem,h₁⟩
  have hv : m x ∈ v.source := by
    change f (m x).val ∈ P.e.source ∧ a.Rep (P.e (f (m x).val)) (P.j (m x).val)
    rw [(m x).property]
    exact ⟨ht.1,by rw [show P.j (m x).val = T.F (P.e t,P.j x.val) from hm x]; exact h₂⟩
  apply direct_in_charts m x u v hu hv
    (disk_changes A hn i x hu).1 (disk_changes A hn i (m x) hv).2
  have hd : DirectAt (fun z => a.k (T.F (P.e t,a.g (0,z)))) (a.k (P.j x.val)) :=
    ⟨smooth_slice T ht.2 a h₁ h₂,hp⟩
  have he : real u x = a.k (P.j x.val) := disk_apply A hn i x
  rw [he]
  apply hd.congr
  have hz : a.k (P.j x.val) ∈ (real u).target := he ▸ (real u).map_source hu
  filter_upwards [(real u).open_target.mem_nhds hz] with z hz'
  change real (disk A hn i t) (m ((real (disk A hn i s)).symm z)) = _
  rw [disk_apply,hm,disk_symm A hn i hz']

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark

end
