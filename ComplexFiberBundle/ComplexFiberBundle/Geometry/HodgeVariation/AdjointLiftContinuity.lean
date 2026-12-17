import ComplexFiberBundle.Geometry.HodgeVariation.AdjointLiftChart
noncomputable section
open Set Filter
open scoped Topology ContDiff
open NonlinearHodge.PaperGeometry.MultiComplexRegularity

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ComplexSemisimple
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {G Z η : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    {H : Charts G Z η} {e : η}

open NzLean.Algebra.SemisimpleAdjointCovering

variable (h : ComplexSemisimple H e)
include h

omit [FiniteDimensional ℂ Z] in
theorem ad_mul (g k : G) :
    adjointAt H e (g*k) = adjointAt H e g * adjointAt H e k := h.adjoint_product _ _

omit [IsTopologicalGroup G] [FiniteDimensional ℂ Z] in
theorem ad_one : adjointAt H e (1:G) = 1 := h.adjoint_unit

omit [FiniteDimensional ℂ Z] in
theorem ad_inv_mul (g : G) : adjointAt H e g⁻¹ * adjointAt H e g = 1 := by
  rw [← h.ad_mul,inv_mul_cancel,h.ad_one]

omit [FiniteDimensional ℂ Z] in
theorem ad_mul_inv (g : G) : adjointAt H e g * adjointAt H e g⁻¹ = 1 := by
  rw [← h.ad_mul,mul_inv_cancel,h.ad_one]

theorem discrete_ad_kernel : IsDiscrete {g : G | adjointAt H e g = 1} := by
  apply isDiscrete_iff_nhdsWithin.mpr
  intro g hg
  change adjointAt H e g = 1 at hg
  have ht : Tendsto (fun x : G => g⁻¹ * x) (𝓝 g) (𝓝 1) := by
    simpa only [id_eq,inv_mul_cancel] using
      (tendsto_const_nhds (x := g⁻¹)).mul (tendsto_id (x := 𝓝 g))
  refine le_antisymm (le_pure_iff.mpr ?_) (pure_le_nhdsWithin hg)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ht.eventually h.local_kernel),
    self_mem_nhdsWithin] with x hx hx'
  change adjointAt H e x = 1 at hx'
  have hx'' : g⁻¹ * x = 1 := hx (by rw [h.ad_mul,hx',← hg,h.ad_inv_mul,hg])
  exact (inv_mul_eq_one.mp hx'').symm

namespace LiftChart
variable (K : LiftChart H e)

theorem connected_lift (X : Type*) [TopologicalSpace X] :
    ∃ W ∈ 𝓝 (1 : Op Z), ∀ {S : Set X}
      (_hs : IsPreconnected S) {f : X → G} (_hc : ContinuousOn f S)
      {a : X} (_ha : a ∈ S) (_he : f a = 1)
      (_hm : ∀ x ∈ S, adjointAt H e (f x) ∈ W),
      ∀ x ∈ S, K.lift (adjointAt H e (f x)) = f x := by
  have hw : ∀ᶠ T : Op Z in 𝓝 1, ContinuousAt K.lift T ∧
      ((∀ x y, T (tangentBracket H e x y) = tangentBracket H e (T x) (T y)) →
        adjointAt H e (K.lift T) = T) := by
    filter_upwards [K.lift_regular h,K.right] with T hT hr using ⟨hT.1,hr⟩
  refine ⟨_,hw,?_⟩
  intro S hs f hc a ha he hm x hx
  let l := fun t => K.lift (adjointAt H e (f t))
  have hl : ContinuousOn l S := fun t ht =>
    ((hm t ht).1.tendsto.comp ((h.adjoint_continuous.tendsto _).comp (hc t ht)))
  have HD : MapsTo (fun t => (l t)⁻¹ * f t) S {g | adjointAt H e g = 1} := by
    intro t ht
    have hi : adjointAt H e (l t) = adjointAt H e (f t) :=
      (hm t ht).2 (h.adjoint_bracket _)
    change adjointAt H e ((l t)⁻¹ * f t) = 1
    rw [h.ad_mul,← hi,h.ad_inv_mul]
  have hr := hs.constant_of_mapsTo h.discrete_ad_kernel (hl.inv.mul hc) HD hx ha
  change (l x)⁻¹ * f x = (l a)⁻¹ * f a at hr
  rw [show l a = 1 by simp only [l,he,h.ad_one,K.lift_one h],he,inv_one,mul_one] at hr
  exact inv_mul_eq_one.mp hr

end LiftChart

omit [FiniteDimensional ℂ Z] [IsTopologicalGroup G] in
private theorem connected_identity (W : Set G) (hW : W ∈ 𝓝 1) :
    ∃ V ∈ 𝓝 (1:G), V ⊆ W ∧ IsPreconnected V := by
  let c := H.c e
  have ho : c 1 ∈ c.target := c.map_source h.identityChart
  have ht : Tendsto c.symm (𝓝 (c 1)) (𝓝 (1:G)) := by
    simpa only [c.left_inv h.identityChart] using (c.symm.continuousAt ho).tendsto
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (c.open_target.mem_nhds ho) (ht hW))
  refine ⟨c.symm '' Metric.ball (c 1) r,?_,image_subset_iff.mpr (fun _ hy => (hs hy).2),
    (convex_ball (c 1) r).isPreconnected.image _
      (c.continuousOn_symm.mono fun _ hy => (hs hy).1)⟩
  filter_upwards [c.open_source.mem_nhds h.identityChart,
    (c.continuousAt h.identityChart) (Metric.ball_mem_nhds _ hr)] with y hy hb
  exact ⟨c y,hb,c.left_inv hy⟩

theorem conjugate_tendsto {ι : Type*} {l : Filter ι} {g x : ι → G} {A B : Op Z}
    (ha : Tendsto (fun i => adjointAt H e (g i)) l (𝓝 A))
    (hb : Tendsto (fun i => adjointAt H e (g i)⁻¹) l (𝓝 B))
    (hab : A * B = 1) (hx : Tendsto x l (𝓝 1)) :
    Tendsto (fun i => g i * x i * (g i)⁻¹) l (𝓝 1) := by
  obtain ⟨K⟩ := h.adjoint_lift_chart
  obtain ⟨W,hW,hconn⟩ := K.connected_lift h G
  have ht : Tendsto (fun p : ι × G => adjointAt H e (g p.1 * p.2 * (g p.1)⁻¹))
      (l ×ˢ 𝓝 1) (𝓝 1) := by
    simp only [h.ad_mul]
    simpa only [Function.comp_def,h.ad_one,mul_one,hab] using
      ((ha.comp (tendsto_fst (g := 𝓝 (1:G)))).mul
        ((h.adjoint_continuous.tendsto 1).comp tendsto_snd)).mul (hb.comp tendsto_fst)
  obtain ⟨U,hU,Y,hY,hu⟩ := mem_prod_iff.mp (ht hW)
  obtain ⟨V,hV,hsub,hc⟩ := h.connected_identity Y hY
  have hl := (K.lift_tendsto h).comp (ht.comp (tendsto_id.prodMk hx))
  apply hl.congr'
  filter_upwards [hU,hx hV] with i hi hy
  exact hconn hc (f := fun y => g i * y * (g i)⁻¹) (by fun_prop)
    (mem_of_mem_nhds hV) (by simp) (fun y hv => hu (a := (i,y)) ⟨hi,hsub hv⟩) _ hy

theorem moving_ratio_tendsto {ι : Type*} {l : Filter ι}
    {m : ι → ℕ} {v w : ι → ℂ} {a : ℕ → ℂ → G} {A B : Op Z} {z : ℂ}
    (ha : Tendsto (fun p : ℕ × ℂ => adjointAt H e (a p.1 p.2)) (atTop ×ˢ 𝓝 z) (𝓝 A))
    (hb : Tendsto (fun p : ℕ × ℂ => adjointAt H e (a p.1 p.2)⁻¹) (atTop ×ˢ 𝓝 z) (𝓝 B))
    (hab : A * B = 1) (hc : ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 z, ContinuousAt (a p.1) p.2)
    (hm : Tendsto m l atTop) (hv : Tendsto v l (𝓝 z)) (hw : Tendsto w l (𝓝 z)) :
    Tendsto (fun i => a (m i) (v i) * (a (m i) (w i))⁻¹) l (𝓝 1) := by
  obtain ⟨K⟩ := h.adjoint_lift_chart
  obtain ⟨U,hU,hconn⟩ := K.connected_lift h ℂ
  have ht : Tendsto (fun p : ι × ℂ => adjointAt H e (a (m p.1) p.2 * (a (m p.1) (w p.1))⁻¹))
      (l ×ˢ 𝓝 z) (𝓝 1) := by
    simp only [h.ad_mul]
    simpa only [Function.comp_def,hab] using
      (ha.comp ((hm.comp (tendsto_fst (g := 𝓝 z))).prodMk tendsto_snd)).mul
        ((hb.comp (hm.prodMk hw)).comp tendsto_fst)
  have he : ∀ᶠ p : ι × ℂ in l ×ˢ 𝓝 z, ContinuousAt (a (m p.1)) p.2 :=
    ((hm.comp tendsto_fst).prodMk tendsto_snd).eventually hc
  obtain ⟨I,hI,Y,hY,hu⟩ := mem_prod_iff.mp (inter_mem (ht hU) he)
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hY
  have hl := (K.lift_tendsto h).comp (ht.comp (tendsto_id.prodMk hv))
  apply hl.congr'
  filter_upwards [hI,hv (Metric.ball_mem_nhds _ hr),hw (Metric.ball_mem_nhds _ hr)] with i hi hy hq
  apply hconn (convex_ball z r).isPreconnected (f := fun y => a (m i) y * (a (m i) (w i))⁻¹)
    _ hq (by simp) (fun y hy' => (hu (a := (i,y)) ⟨hi,hs hy'⟩).1) _ hy
  exact fun y hy' => ((hu (a := (i,y)) ⟨hi,hs hy'⟩).2.mul continuousAt_const).continuousWithinAt


end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ComplexSemisimple
end
