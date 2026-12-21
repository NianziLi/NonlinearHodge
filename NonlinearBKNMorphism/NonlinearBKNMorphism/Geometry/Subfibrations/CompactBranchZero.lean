import NonlinearBKNMorphism.Geometry.Subfibrations.CompactBranchRank
import NonlinearBKNMorphism.Geometry.Subfibrations.CompactBranchCone
import Mathlib.Analysis.Analytic.Order

/-!
# Cones over critical values have measure zero

Remove the points at which the image of the critical set locally has
null cone. On the remaining set every analytic equation vanishes along
with its first derivatives, by the regular hypersurface calculation.
Iteration and the identity principle on lines would force the Jacobian
to vanish on a ball, contrary to discreteness of the fibers.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.CompactBranch

open Set Filter Topology NonlinearHodge.PaperGeometry
open scoped Manifold ContDiff

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]

set_option maxHeartbeats 1200000

open MeasureTheory Metric

omit [FiniteDimensional ℂ D] in
private theorem derivatives {U W : Set D} (ho : IsOpen U) (h : W ⊆ U)
    (hd : ∀ q : D → ℂ, AnalyticOnNhd ℂ q U → (∀ z ∈ W, q z = 0) →
      ∀ z ∈ W, fderiv ℂ q z = 0)
    (g : D → ℂ) (hg : AnalyticOnNhd ℂ g U) (hw : ∀ z ∈ W, g z = 0)
    {x : D} (hx : x ∈ W) :
    ∀ᶠ y in 𝓝 x, g y = 0 := by
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (h hx))
  filter_upwards [Metric.ball_mem_nhds x (half_pos hr)] with y hy
  let v := y - x
  let b := fun t : ℂ => x + t • v
  have b0 : b 0 = x := by simp [b]
  have b1 : b 1 = y := by simp [b,v]
  have ab (t : ℂ) : AnalyticAt ℂ b t := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have db (t : ℂ) : HasDerivAt b v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  have nb : ∀ᶠ t in 𝓝 (0:ℂ), b t ∈ U :=
    (ab 0).continuousAt.eventually (ho.eventually_mem (b0.symm ▸ h hx))
  have ag : AnalyticOnNhd ℂ (g ∘ b) (ball 0 2) := by
    intro t ht
    apply AnalyticAt.comp _ (ab t)
    apply hg
    apply hu
    rw [mem_ball,dist_eq_norm]
    simp only [b,add_sub_cancel_left,norm_smul]
    have h₁ : ‖v‖ < r/2 := by rwa [mem_ball,dist_eq_norm] at hy
    rw [mem_ball,dist_zero_right] at ht
    nlinarith [norm_nonneg t]
  have aux (k : ℕ) : ∃ q : D → ℂ, AnalyticOnNhd ℂ q U ∧ (∀ z ∈ W, q z = 0) ∧
      iteratedDeriv k (g ∘ b) =ᶠ[𝓝 0] q ∘ b := by
    induction k with
    | zero => exact ⟨g,hg,hw,by rw [iteratedDeriv_zero]⟩
    | succ k ih =>
      obtain ⟨q,hq,hz,he⟩ := ih
      refine ⟨fun z => fderiv ℂ q z v,fun z h' =>
        ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp (hq z h').fderiv,?_,?_⟩
      · intro z h'
        exact DFunLike.congr_fun (hd q hq hz z h') v
      rw [iteratedDeriv_succ]
      apply he.deriv.trans
      filter_upwards [nb] with t ht
      exact ((hq _ ht).differentiableAt.hasFDerivAt.comp_hasDerivAt t (db t)).deriv
  have h₀ : (0:ℂ) ∈ ball 0 2 := Metric.mem_ball_self (by norm_num)
  have ht : analyticOrderAt (g ∘ b) 0 = ⊤ := by
    apply ENat.eq_top_iff_forall_ge.mpr
    intro n
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (ag _ h₀)).mpr
    intro k _
    obtain ⟨q,_,hz,he⟩ := aux k
    rw [he.self_of_nhds,Function.comp_apply,b0]
    exact hz _ hx
  have h₁ : (1:ℂ) ∈ ball 0 2 := by simp [mem_ball]
  have he := ag.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const)
    (convex_ball (0:ℂ) 2).isPreconnected h₀ (analyticOrderAt_eq_top.mp ht) h₁
  exact (congrArg g b1).symm.trans he

variable [MeasurableSpace D] [BorelSpace D] (μ : Measure D) [μ.IsAddHaarMeasure]
  (b : D)

theorem critical_cone {f : D → D} {U : Set D} (ho : IsOpen U) (hf : AnalyticOnNhd ℂ f U)
    (hi : ∀ x ∈ U, ∀ᶠ y in 𝓝 x, f y = f x → y = x) :
    μ (cone b (f '' (U ∩ jac f ⁻¹' {0}))) = 0 := by
  let A := U ∩ jac f ⁻¹' {0}
  let W := {x | x ∈ A ∧ ∀ V ∈ 𝓝 x, μ (cone b (f '' (V ∩ A))) ≠ 0}
  have hw : W ⊆ U := fun _ h => h.1.1
  have hn : μ (cone b (f '' (A \ W))) = 0 := by
    have h (x : D) : ∃ V : Set D, V ∈ 𝓝[A \ W] x ∧
        (x ∈ A \ W → μ (cone b (f '' V)) = 0) := by
      by_cases hx : x ∈ A \ W
      · have hh : ¬ ∀ V ∈ 𝓝 x, μ (cone b (f '' (V ∩ A))) ≠ 0 := fun q => hx.2 ⟨hx.1,q⟩
        push Not at hh
        obtain ⟨V,hV,hz⟩ := hh
        exact ⟨V ∩ A,inter_mem (mem_nhdsWithin_of_mem_nhds hV)
          (mem_of_superset self_mem_nhdsWithin sdiff_subset),fun _ => hz⟩
      exact ⟨univ,univ_mem,fun h => (hx h).elim⟩
    choose V hV he using h
    obtain ⟨t,ht,hc,hsub⟩ := TopologicalSpace.countable_cover_nhdsWithin
      (s := A \ W) (f := V) (fun y _ => hV y)
    exact cone_null_of_cover μ b hc hsub (fun i hi' => he i (ht hi'))
  have hd (q : D → ℂ) (hq : AnalyticOnNhd ℂ q U) (hz : ∀ z ∈ W, q z = 0)
      (x : D) (hx : x ∈ W) : fderiv ℂ q x = 0 := by
    by_contra he
    obtain ⟨V,hV,h₀⟩ := regular_cone μ b (hf x (hw hx)) (hq x (hw hx)) he
    apply hx.2 V hV
    refine measure_mono_null ?_ (measure_union_null hn h₀)
    rintro _ ⟨_,⟨z,⟨hzV,hzA⟩,rfl⟩,t,rfl⟩
    by_cases hh : z ∈ W
    · exact Or.inr ⟨f z,⟨z,⟨hzV,hz z hh⟩,rfl⟩,t,rfl⟩
    · exact Or.inl ⟨f z,⟨z,⟨hzA,hh⟩,rfl⟩,t,rfl⟩
  have h₀ : W = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hq := derivatives ho hw hd (jac f) (fun z hz => jac_analytic (hf z hz))
      (fun _ h => h.1.2) hx
    obtain ⟨V,hV,ho',hx'⟩ := _root_.mem_nhds_iff.mp (hq.and (ho.eventually_mem (hw hx)))
    obtain ⟨y,hy,hy'⟩ := regular_somewhere ho' ⟨x,hx'⟩ (fun z hz => hf z (hV hz).2)
      (fun z hz => hi z (hV hz).2)
    exact hy' (hV hy).1
  rwa [h₀,sdiff_empty] at hn

end NonlinearBKNMorphism.Subfibrations.CompactBranch
