import ComplexFiberBundle.Geometry.HodgeVariation.GroupCoordinateProduct

noncomputable section
open Set Filter Topology
open scoped ContDiff
open NonlinearHodge.PaperGeometry.LocalDolbeault
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.LieCharts

set_option maxHeartbeats 2400000

variable {G : Type*} [Group G] [TopologicalSpace G] (L : LieCharts G)

/-- Right-invariant vector field of minus the (0,1) coefficient, in the
chart of the identity. Its centre need not have coordinate zero. -/
def barField (B : ℂ → Coord L.dim) (q : ℂ × Coord L.dim) : Coord L.dim :=
  fderiv ℂ (groupProductInChart (L.coord 1)) (L.coord 1 1,q.2) (-B q.1,0)

theorem barField_smooth {B : ℂ → Coord L.dim} {p : ℂ}
    (hB : ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ B z) :
    ∀ᶠ q in 𝓝 (p,L.coord 1 1), ContDiffAt ℝ ∞ (L.barField B) q := by
  let M := Coord L.dim × Coord L.dim
  let H := fun q : ℂ × Coord L.dim => (L.coord 1 1,q.2)
  have hd : ContDiff ℝ ∞ H := contDiff_const.prodMk contDiff_snd
  have ev : ContDiff ℂ ∞ (fun q : (M →L[ℂ] Coord L.dim) × M => q.1 q.2) :=
    contDiff_fst.clm_apply contDiff_snd
  filter_upwards [hd.continuous.continuousAt (x := (p,L.coord 1 1)) |>.eventually
      L.product_smooth_near, (continuous_fst.continuousAt (x := (p,L.coord 1 1))).eventually hB]
      with q hq hb
  have hr : ContDiffAt ℂ ∞ (fderiv ℂ (groupProductInChart (L.coord 1))) (H q) :=
    hq.fderiv_right (by simp)
  have hs := ((hr.restrict_scalars ℝ).comp q (f := H) hd.contDiffAt).prodMk
    (((hb.comp q (f := Prod.fst) contDiffAt_fst).neg).prodMk (contDiffAt_const (c := (0 : Coord L.dim))))
  exact (ev.restrict_scalars ℝ).contDiffAt.comp q hs

theorem dbar_coordinate {d : ℕ} {f : ℂ → Coord d} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (i : Fin d) :
    dbar (fun w => f w i) z 1 = dbar f z 1 i := by
  let e : Coord d →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have h := dbar_holomorphic_comp (g := e) e.differentiableAt hf 1
  rw [e.fderiv] at h
  exact h

/-- Restore the right logarithmic differential after solving the
equation in the identity chart. -/
theorem dbar_right {f : ℂ → Coord L.dim} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hv : f z ∈ (L.coord 1).target) (hi : ((L.coord 1).symm (f z))⁻¹ ∈ (L.coord 1).source)
    {B : ℂ → Coord L.dim} (he : dbar f z 1 = L.barField B (z,f z)) :
    dbar (fun w => L.coord 1 ((L.coord 1).symm (f w) * ((L.coord 1).symm (f z))⁻¹)) z 1 =
      -B z := by
  let e := L.coord 1
  let m := groupProductInChart e
  let o := e 1
  let v := f z
  let g := e.symm v
  let k := e (g⁻¹)
  let R := fun u => m (u,v)
  let Q := fun u => m (u,k)
  have ho : o ∈ e.target := e.map_source (L.mem 1)
  have ho' : e.symm o = 1 := e.left_inv (L.mem 1)
  have hk : e.symm k = g⁻¹ := e.left_inv hi
  have hg : g ∈ e.source := e.map_target hv
  have hm : DifferentiableAt ℂ m (o,v) :=
    L.product_diff 1 1 1 ho hv (by change e.symm o * g ∈ e.source; rwa [ho',one_mul])
  have hn : DifferentiableAt ℂ m (v,k) := by
    apply L.product_diff 1 1 1 hv (e.map_source hi)
    change g * e.symm k ∈ e.source
    rw [hk,mul_inv_cancel]
    exact L.mem 1
  have hr : R o = v := by
    change e (e.symm o * e.symm v) = v
    rw [ho',one_mul,e.right_inv hv]
  have dr := hm.hasFDerivAt.comp o (f := fun u => (u,v))
    ((hasFDerivAt_id (𝕜 := ℂ) o).prodMk (hasFDerivAt_const v o))
  have dr' : DifferentiableAt ℂ R o := dr.differentiableAt
  have dq : DifferentiableAt ℂ Q v := hn.comp v (f := fun u => (u,k))
    (differentiableAt_id.prodMk (differentiableAt_const k))
  have hd : dbar f z 1 = fderiv ℂ R o (-B z) := by
    have eR : fderiv ℂ R o = _ := dr.fderiv
    rw [eR,he]
    rfl
  have hiq : Q ∘ R =ᶠ[𝓝 o] id := by
    have c : ContinuousAt (fun u => e.symm u * g) o := L.contMul.continuousAt.comp
      (f := fun u => (e.symm u,g)) ((e.continuousAt_symm ho).prodMk continuousAt_const)
    have h : e.symm o * g ∈ e.source := by rwa [ho',one_mul]
    filter_upwards [e.open_target.mem_nhds ho,c (e.open_source.mem_nhds h)] with u hu hu'
    change e (e.symm (e (e.symm u * g)) * e.symm k) = u
    change e.symm u * g ∈ e.source at hu'
    rw [e.left_inv hu',hk,mul_assoc,mul_inv_cancel,mul_one,e.right_inv hu]
  have hcancel := hiq.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp o (show DifferentiableAt ℂ Q (R o) by rwa [hr]) dr',hr,fderiv_id] at hcancel
  have h := dbar_holomorphic_comp (g := Q) (f := f) dq hf 1
  rw [hd] at h
  change dbar (Q ∘ f) z 1 = ((fderiv ℂ Q v).comp (fderiv ℂ R o)) (-B z) at h
  rw [hcancel] at h
  change dbar (fun w => e (e.symm (f w) * e.symm k)) z 1 = -B z at h
  rw [hk] at h
  exact h

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.LieCharts
end
