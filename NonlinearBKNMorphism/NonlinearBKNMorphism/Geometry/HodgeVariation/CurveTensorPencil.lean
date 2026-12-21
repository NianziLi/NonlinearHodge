import NonlinearBKNMorphism.Geometry.HodgeVariation.CurveTensors

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
open NonlinearHodge.PaperGeometry.LocalDolbeault
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.CurveTensor
open DiskParametrix
set_option maxHeartbeats 2400000
variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]


theorem germ_lift {i x : X} (hx : x ∈ (chartAt ℂ i).source) {P : ℂ → Prop}
    (he : ∀ᶠ y in 𝓝 x, P (chartAt ℂ i y)) : ∀ᶠ z in 𝓝 (chartAt ℂ i x), P z := by
  let e := chartAt ℂ i
  have hc := e.continuousAt_symm (e.map_source hx)
  rw [show x = e.symm (e x) from (e.left_inv hx).symm] at he
  filter_upwards [e.open_target.mem_nhds (e.map_source hx),
    hc.preimage_mem_nhds he] with t ht ht'
  exact (e.right_inv ht) ▸ (show P (e (e.symm t)) from ht')

theorem mul_coeff (h : ComplexAtlas X) {p q a b c d : ℤ} (hp : p = a+c) (hq : q = b+d)
    (f g : X → ℂ) {i x : X} (hx : x ∈ (chartAt ℂ i).source) :
    coeff p q (f * g) i (chartAt ℂ i x) =
      coeff a b f i (chartAt ℂ i x) * coeff c d g i (chartAt ℂ i x) := by
  have hn := change_ne h hx
  simp only [coeff_at _ _ _ hx,hp,hq,zpow_add₀ hn,zpow_add₀ (star_ne_zero.mpr hn),Pi.mul_apply]
  ring

theorem mul_mem (h : ComplexAtlas X) {p q a b c d : ℤ} (hp : p = a+c) (hq : q = b+d)
    (f : ↥(forms X a b)) (g : ↥(forms X c d)) : f.val * g.val ∈ forms X p q := by
  intro i x hx
  apply ((smooth _ _ f i x hx).mul (smooth _ _ g i x hx)).congr_of_eventuallyEq
  apply germ_lift hx
  filter_upwards [(chartAt ℂ i).open_source.mem_nhds hx] with y hy
  exact mul_coeff h hp hq _ _ hy

def mult (h : ComplexAtlas X) {a b c d : ℤ} (p q : ℤ)
    (f : ↥(forms X a b)) (g : ↥(forms X c d)) (hp : p = a+c := by omega)
    (hq : q = b+d := by omega) : ↥(forms X p q) := ⟨_,mul_mem h hp hq f g⟩

theorem dbar_mul {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dbar (fun t => f t * g t) z 1 = f z * dbar g z 1 + g z * dbar f z 1 := by
  simp only [dbar,fderiv_fun_mul hf hg,antiPart_apply,add_apply,
    smul_apply,smul_eq_mul]
  ring

theorem delta_mul (h : ComplexAtlas X) {p a c : ℤ} (f : ↥(forms X a 0))
    (g : ↥(forms X c 0)) (x : X) (hp : p = a+c) :
    (delta h p (mult h p 0 f g hp)).val x =
      f.val x * (delta h c g).val x + g.val x * (delta h a f).val x := by
  let e := chartAt ℂ x
  have hx := mem_chart_source ℂ x
  have he : coeff p 0 (f.val * g.val) x =ᶠ[𝓝 (e x)]
      fun t => coeff a 0 f.val x t * coeff c 0 g.val x t := by
    apply germ_lift hx
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact mul_coeff h hp (show (0:ℤ) = 0+0 from rfl) _ _ hy
  change dbar (coeff p 0 (f.val * g.val) x) (e x) 1 = _
  rw [dbar_congr_germ he,dbar_mul ((smooth _ _ f x x hx).differentiableAt (by simp))
    ((smooth _ _ g x x hx).differentiableAt (by simp))]
  simp only [coeff_center]
  rfl

theorem div_mem (h : ComplexAtlas X) {p q a c : ℤ} (hp : p = a-c)
    (f : ↥(forms X a q)) (g : ↥(forms X c 0))
    (hz : ∀ x, g.val x = 0 → ∀ᶠ y in 𝓝 x, f.val y = 0) :
    f.val / g.val ∈ forms X p q := by
  intro i x hx
  by_cases hg : g.val x = 0
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    apply germ_lift hx
    filter_upwards [(chartAt ℂ i).open_source.mem_nhds hx,hz x hg] with y hy he
    simp [coeff_at _ _ _ hy,he]
  · have hn : coeff c 0 g.val i (chartAt ℂ i x) ≠ 0 := by
      rw [coeff_at _ _ _ hx]
      exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (change_ne h hx))
        (by simp)) hg
    apply ((smooth _ _ f i x hx).mul ((smooth _ _ g i x hx).inv hn)).congr_of_eventuallyEq
    apply germ_lift hx
    filter_upwards [(chartAt ℂ i).open_source.mem_nhds hx] with y hy
    simp only [Pi.div_apply,Pi.inv_apply,coeff_at _ _ _ hy,hp,zpow_sub₀ (change_ne h hy),zpow_zero,mul_one]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.CurveTensor
end

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
open NonlinearHodge.PaperGeometry.LocalDolbeault
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.CurveTensor
open DiskParametrix
set_option maxHeartbeats 2400000
variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]


def frame (p : ℤ) (s x : X) := jac (chartAt ℂ x) (chartAt ℂ s) x ^ p

theorem frame_at (h : ComplexAtlas X) (p : ℤ) {s i x : X}
    (hs : x ∈ (chartAt ℂ s).source) (hi : x ∈ (chartAt ℂ i).source) :
    coeff p 0 (frame p s) i (chartAt ℂ i x) =
      deriv (chartAt ℂ s ∘ (chartAt ℂ i).symm) (chartAt ℂ i x) ^ p := by
  have hx := mem_chart_source ℂ x
  rw [coeff_at _ _ _ hi,zpow_zero,mul_one,mul_comm]
  unfold frame change
  rw [← mul_zpow,jac_chain hi hx (h i x x hi hx) (h x s x hx hs)]
  rfl

theorem frame_analytic (h : ComplexAtlas X) (p : ℤ) {s i x : X}
    (hs : x ∈ (chartAt ℂ s).source) (hi : x ∈ (chartAt ℂ i).source) :
    AnalyticAt ℂ (fun t => deriv (chartAt ℂ s ∘ (chartAt ℂ i).symm) t ^ p)
      (chartAt ℂ i x) :=
  (h i s x hi hs).deriv.zpow (right_ne_zero_of_mul_eq_one
    (jac_inv hi hs (h i s x hi hs) (h s i x hs hi)))

variable [T2Space X]

theorem single_frame (h : ComplexAtlas X) (p : ℤ) (s : X) (U : Set X) (hu : U ∈ 𝓝 s) :
    ∃ f : ↥(forms X p 0), f.val =ᶠ[𝓝 s] frame p s ∧
      ∀ x ∉ U, ∀ᶠ y in 𝓝 x, f.val y = 0 := by
  classical
  let e := chartAt ℂ s
  have hs : s ∈ e.source := mem_chart_source ℂ s
  have hn : e.target ∩ e.symm ⁻¹' U ∈ 𝓝 (e s) := by
    refine inter_mem (e.open_target.mem_nhds (e.map_source hs)) ?_
    apply (e.continuousAt_symm (e.map_source hs)).preimage_mem_nhds
    rwa [e.left_inv hs]
  obtain ⟨r,hr,hr'⟩ := nhds_basis_closedBall.mem_iff.mp hn
  let b : ContDiffBump (e s) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let V := e.symm '' closedBall (e s) r
  have hc : IsClosed V :=
    ((isCompact_closedBall _ r).image_of_continuousOn
      (e.symm.continuousOn.mono (fun _ hz => (hr' hz).1))).isClosed
  have hv {x} (hx : x ∈ V) : x ∈ e.source ∧ x ∈ U := by
    obtain ⟨t,ht,rfl⟩ := hx
    exact ⟨e.map_target (hr' ht).1,(hr' ht).2⟩
  let g : X → ℂ := fun x => if x ∈ e.source then (b (e x) : ℂ) * frame p s x else 0
  have off {x} (hx : x ∉ V) : g x = 0 := by
    dsimp [g]
    split
    · rename_i hx'
      have hh : r ≤ dist (e x) (e s) :=
        (lt_of_not_ge (fun ht => hx ⟨e x,mem_closedBall.mpr ht,e.left_inv hx'⟩)).le
      rw [b.zero_of_le_dist hh,Complex.ofReal_zero,zero_mul]
    · rfl
  have hm : g ∈ forms X p 0 := by
    intro i x hi
    let d := chartAt ℂ i
    by_cases hx : x ∈ e.source
    · have ha : AnalyticAt ℂ (e ∘ d.symm) (d x) := h i s x hi hx
      have hb : ContDiffAt ℝ ∞ (fun t => (b ((e ∘ d.symm) t) : ℂ)) (d x) :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp _ (b.contDiff.contDiffAt.comp _
          (ha.contDiffAt.restrict_scalars ℝ))
      apply (hb.mul ((frame_analytic h p hx hi).contDiffAt.restrict_scalars ℝ)).congr_of_eventuallyEq
      apply germ_lift hi
      filter_upwards [d.open_source.mem_nhds hi,e.open_source.mem_nhds hx] with y h1 h2
      rw [← frame_at h p h2 h1,coeff_at _ _ _ h1,coeff_at _ _ _ h1]
      change _ * g y = (b (e (d.symm (d y))) : ℂ) * _
      rw [d.left_inv h1,show g y = _ from ite_eq_left h2]
      ring
    · have hn : x ∉ V := fun h => hx (hv h).1
      apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
      apply germ_lift hi
      filter_upwards [d.open_source.mem_nhds hi,hc.isOpen_compl.mem_nhds hn] with y h1 h2
      rw [coeff_at _ _ _ h1,off h2,mul_zero]
  refine ⟨⟨g,hm⟩,?_,?_⟩
  · filter_upwards [e.open_source.mem_nhds hs,
      (e.continuousAt hs).preimage_mem_nhds (closedBall_mem_nhds (e s) b.rIn_pos)] with y hy hy'
    dsimp [g]
    rw [ite_eq_left hy,b.one_of_mem_closedBall hy',Complex.ofReal_one,one_mul]
  · intro x hx
    have hn : x ∉ V := fun h => hx (hv h).2
    filter_upwards [hc.isOpen_compl.mem_nhds hn] with y hy
    exact off hy

theorem frames_near (h : ComplexAtlas X) (p : ℤ) {S : Set X} (hf : S.Finite) :
    ∃ f : ↥(forms X p 0), ∀ s ∈ S, f.val =ᶠ[𝓝 s] frame p s := by
  classical
  let := hf.fintype
  choose a ha hb using fun s : S => single_frame h p s.val (S \ {s.val})ᶜ
    ((hf.sdiff (t := {s.val})).isClosed.isOpen_compl.mem_nhds (by simp))
  refine ⟨∑ s : S, a s,?_⟩
  intro s hs
  let i : S := ⟨s,hs⟩
  have he (j : S) : ∀ᶠ y in 𝓝 s, j ≠ i → (a j).val y = 0 := by
    by_cases hj : j = i
    · exact Eventually.of_forall (fun _ h => (h hj).elim)
    · have hj' : s ≠ j.val := fun h => hj (Subtype.ext h.symm)
      exact (hb j s (by simp [hs,hj'])).mono (fun _ h _ => h)
  filter_upwards [ha i,Filter.eventually_all.mpr he] with y hy hy'
  rw [Submodule.coe_sum,Finset.sum_apply,Finset.sum_eq_single i]
  · exact hy
  · exact fun j _ hj => hy' j hj
  · simp

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.CurveTensor
end

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
open NonlinearHodge.PaperGeometry.LocalDolbeault
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.CurveTensor
open DiskParametrix
set_option maxHeartbeats 2400000
variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]


structure Pencil (h : ComplexAtlas X) where
  firstForm : ↥(forms X 1 0)
  η : ↥(forms X 1 0)
  α : ↥(forms X (-1) 0)
  β : ↥(forms X (-1) 0)
  γ : ↥(forms X 0 1)
  split : ∀ x, firstForm.val x * α.val x + η.val x * β.val x = 1
  hol : delta h 1 firstForm = 0
  lift : ∀ x, (delta h 1 η).val x = firstForm.val x * γ.val x

theorem frame_hol (h : ComplexAtlas X) {p : ℤ} {s : X} {a : ↥(forms X p 0)}
    (ha : a.val =ᶠ[𝓝 s] frame p s) : ∀ᶠ y in 𝓝 s, (delta h p a).val y = 0 := by
  filter_upwards [eventually_eventually_nhds.mpr ha,
    (chartAt ℂ s).open_source.mem_nhds (mem_chart_source ℂ s)] with y hy hs
  have ht := mem_chart_source ℂ y
  have he : AnalyticAt ℂ (coeff p 0 a.val y) (chartAt ℂ y y) := by
    apply (frame_analytic h p hs ht).congr
    apply germ_lift ht
    filter_upwards [hy,(chartAt ℂ y).open_source.mem_nhds ht,
      (chartAt ℂ s).open_source.mem_nhds hs] with z hz h1 h2
    rw [← frame_at h p h2 h1,coeff_at _ _ _ h1,coeff_at _ _ _ h1,hz]
  change dbar (coeff p 0 a.val y) (chartAt ℂ y y) 1 = 0
  rw [dbar_eq_zero_of_differentiableAt he.differentiableAt]
  rfl

theorem pencil_of_finite_zeros [T2Space X] (h : ComplexAtlas X) (w : ↥(forms X 1 0))
    (hw : delta h 1 w = 0) (hf : {x | w.val x = 0}.Finite) : Nonempty (Pencil h) := by
  obtain ⟨a,ha⟩ := frames_near h 1 hf
  obtain ⟨b,hb⟩ := frames_near h (-1) hf
  let e : ↥(forms X 0 0) := ⟨1,by
    intro i x hx
    rw [show coeff 0 0 (1 : X → ℂ) i = fun _ => (1:ℂ) from by funext; simp [coeff]]
    exact contDiffAt_const⟩
  let f := e - mult h 0 0 a b
  have hz (x : X) (hx : w.val x = 0) : ∀ᶠ y in 𝓝 x, f.val y = 0 := by
    filter_upwards [ha x hx,hb x hx,(chartAt ℂ x).open_source.mem_nhds
      (mem_chart_source ℂ x)] with y hy hy' hy''
    have ht := mem_chart_source ℂ y
    have hn := right_ne_zero_of_mul_eq_one (jac_inv ht hy'' (h y x y ht hy'') (h x y y hy'' ht))
    change 1 - a.val y * b.val y = 0
    rw [hy,hy']
    simp [frame,hn]
  have hd (x : X) (hx : w.val x = 0) : ∀ᶠ y in 𝓝 x, (delta h 1 a).val y = 0 :=
    frame_hol h (ha x hx)
  refine ⟨⟨w,a,⟨_,div_mem h (by decide : (-1:ℤ) = 0-1) f w hz⟩,b,
    ⟨_,div_mem h (by decide : (0:ℤ) = 1-1) (delta h 1 a) w hd⟩,?_,hw,?_⟩⟩
  · intro x
    change w.val x * ((1 - a.val x * b.val x) / w.val x) + a.val x * b.val x = 1
    by_cases he : w.val x = 0
    · have h' : 1 - a.val x * b.val x = 0 := (hz x he).self_of_nhds
      rw [he,zero_mul,zero_add,← sub_eq_zero.mp h']
    · rw [mul_div_cancel₀ _ he,sub_add_cancel]
  · intro x
    change (delta h 1 a).val x = w.val x * ((delta h 1 a).val x / w.val x)
    by_cases he : w.val x = 0
    · rw [he,zero_mul]
      exact (hd x he).self_of_nhds
    · exact (mul_div_cancel₀ _ he).symm

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.CurveTensor
end
