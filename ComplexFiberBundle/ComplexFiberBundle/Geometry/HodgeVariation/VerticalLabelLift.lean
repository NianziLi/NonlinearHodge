import ComplexFiberBundle.Geometry.HodgeVariation.ChartLevelLift
import ComplexFiberBundle.Geometry.HodgeVariation.FiniteSliceProjection
import ComplexFiberBundle.Geometry.HodgeVariation.CommonFrameRefinement
import ComplexFiberBundle.Geometry.HodgeVariation.MarkedRelativeHiggs

noncomputable section
open Set Filter
open scoped Topology ContDiff Classical
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
open Unramified JointReal

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {X Y G B E Z ι κ η F : Type*}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B] [TopologicalSpace G] [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {A : Atlas Y E X G ι} {c : B → κ → OpenPartialHomeomorph X ℂ}
  {H : Charts G Z η} {e : η} {N : ComplexBase B}
  {n : ℕ}
  {O : FiniteSlices (Space F (X := fun _ => X) (V := fun _ => Y) (fun _ => A) c H e)}
  {i : O.I} {U : Set (Coord (O.d i))}

open FamilyParam

/-- The analytic level locus of the base chart carries a genuine
fixed-curve family, so its map to any fixed-fiber uniformizer through
the center has a holomorphic ambient representative. -/
theorem vertical_label_lift (hp : N.plots (O.dom i) (Sigma.fst ∘ O.w i))
    (ho : IsOpen U) (hu : 0 ∈ U)
    (hf : families F (X := fun _ => X) (V := fun _ => Y) (fun _ => A) c H e N
      (openParam U ho) (fun t => O.label i t.val))
    (C : GeometricChart (fixed F A (c (O.label i 0).1) H e)) (x : C.D.Pts)
    (hx : C.c x = (O.label i 0).2) :
    ∃ f : Coord (O.d i) → Coord C.D.dim, f 0 = x.val ∧ AnalyticAt ℂ f 0 ∧
      ∀ᶠ z in 𝓝 0, O.baseExpression i Sigma.fst N z = O.baseExpression i Sigma.fst N 0 →
        f z ∈ C.D.region ∧ O.label i z = ⟨(O.label i 0).1,C.c (ret x (f z))⟩ := by
  let b := (O.label i 0).1
  let a := O.label i
  let v : Coord (O.d i) → Fiber F A (c b) H e :=
    fun z => if h : (a z).1 = b then h ▸ (a z).2 else C.c x
  have ev (z) (hz : (a z).1 = b) : a z = ⟨b,v z⟩ := by
    simp only [v,dite_eq_left hz]
    have h (t : B) (ht : (a z).1 = t) : a z = ⟨t,ht ▸ (a z).2⟩ := by
      subst t
      rfl
    exact h b hz
  have v0 : v 0 = C.c x := by simp [v,a,b,hx]
  let P := O.baseExpression i Sigma.fst N
  have ep : AnalyticAt ℂ (fun z => P z - P 0) 0 := (O.base_analytic i _ _ hp).sub analyticAt_const
  have hl : ∀ᶠ z in 𝓝 0, z ∈ U ∧ (P z = P 0 → (a z).1 = b) := by
    have hu' : {u : (O.dom i).Pts | (O.w i u).1 ∈ (N.c b).source} ∈ 𝓝 (O.center i) :=
      (hp.1.continuousAt (x := O.center i)).eventually
        ((N.c b).open_source.eventually_mem (N.mem b))
    have ht := (O.op i).isOpenMap_subtype_val.image_mem_nhds hu'
    filter_upwards [ho.mem_nhds hu,ht] with z hz hz'
    obtain ⟨u,hu',rfl⟩ := hz'
    exact ⟨hz,fun e => (N.c b).injOn hu' (N.mem b) e⟩
  obtain ⟨f,hf,df,he⟩ := level_lift (fixed_stable _ _ _ _ _) C x v v0 ep
    (sub_self _) hl (by
    intro Q g hg hm hz
    have hg' : Continuous g := by
      apply continuous_iff_continuousAt.mpr
      intro t
      obtain ⟨u,du,eu⟩ := hg t
      exact (du.self_of_nhds.continuousAt.comp
        (continuous_subtype_val.continuousAt (x := t))).congr eu
    let k : Q.Pts → (openParam U ho).Pts := fun t => ⟨g t,(hm t).1⟩
    have hk : ParamHol Q (openParam U ho) k := ⟨hg'.subtype_mk _,hg⟩
    have heq : a ∘ g = fun t => ⟨b,v (g t)⟩ :=
      funext fun t => ev _ ((hm t).2 (sub_eq_zero.mp (hz t)))
    have hh : families F (X := fun _ => X) (V := fun _ => Y) (fun _ => A) c H e N
        Q (a ∘ g) :=
      families_stable F _ _ _ _ N _ _ _ k hf hk
    rw [heq] at hh
    exact Descent.family_map (fixed_stable F A (c b) H e) _ _ hh.2)
  refine ⟨f,hf,df,?_⟩
  filter_upwards [he,hl] with z h l
  intro hz
  obtain ⟨hz',eq⟩ := h (sub_eq_zero.mpr hz)
  exact ⟨hz',by rw [eq]; exact ev z (l.2 hz)⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
