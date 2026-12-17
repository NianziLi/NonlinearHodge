import ComplexFiberBundle.Geometry.HodgeVariation.HiggsGlobalEvaluation


noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open ComplexFiberBundle.Geometry.HodgeVariation.HiggsEquation
open ComplexFiberBundle.Geometry.HodgeVariation.SobolevPoint
namespace ComplexFiberBundle.Geometry.HodgeVariation.HiggsHilbert
variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}

open LieAlgebra
open ComplexFiberBundle.Geometry.Energy.HiggsJets
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticInvariant
open Complex

variable {G L : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [LieRing L] [LieAlgebra ℂ L] {n : ℕ}
  {Y : Type*} [TopologicalSpace Y] {C : GroupFrame G L n} {P : Principal C j Y}


variable {s : Finset (Disc j)}

def fromDisc (d : Disc j) (z : ℂ) : Plane :=
  ((z-d.a).re/(2*d.r)+1/2,(z-d.a).im/(2*d.r)+1/2)

lemma fromDisc_left (d : Disc j) (p : box) :
    fromDisc d (squareMap d.a (2*d.r) p) = p.val := by
  have hr := d.pos
  apply Prod.ext <;> simp [fromDisc,squareMap] <;> field_simp <;> ring

def fromInner (d : Disc j) (z : ball d.a d.r) : box :=
  ⟨fromDisc d z,by
    have hr := d.pos
    have h : z.val ∈ ball d.a ((2*d.r)/2) := by
      rw [mul_div_cancel_left₀ _ (show (2:ℝ) ≠ 0 by norm_num)]
      exact z.property
    obtain ⟨p,hp⟩ := covers_ball d.a (2*d.r) (by linarith) _ h
    rw [← hp,fromDisc_left]
    exact p.property⟩

lemma fromInner_right (d : Disc j) (z : ball d.a d.r) :
    squareMap d.a (2*d.r) (fromInner d z) = z.val := by
  have hr := d.pos
  have h : z.val ∈ ball d.a ((2*d.r)/2) := by
    rw [mul_div_cancel_left₀ _ (show (2:ℝ) ≠ 0 by norm_num)]
    exact z.property
  obtain ⟨p,hp⟩ := covers_ball d.a (2*d.r) (by linarith) _ h
  change squareMap d.a (2*d.r) (fromDisc d z.val) = z.val
  rw [← hp,fromDisc_left]

lemma fromInner_continuous (d : Disc j) : Continuous (fromInner d) := by
  have h : Continuous (fromDisc d) := by
    unfold fromDisc
    fun_prop
  exact (h.comp continuous_subtype_val).subtype_mk _

theorem value_inner (P : Principal C j Y) (hs : Covers s) (d : s) (b : Bool)
    (v : Space P s) :
    ContinuousOn (fun z => value P hs b d.val.i z v) (ball d.val.a d.val.r) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_pi
  intro k
  have h := (representative (v.val (d,b) k)).continuous.comp (fromInner_continuous d.val)
  apply h.congr
  intro z
  change _ = value P hs b d.val.i z.val v k
  exact congrArg (fun e : Space P s →L[ℂ] (Fin n → ℂ) => e v k)
    (((value_local P hs d b (fromInner d.val z)).symm).trans (by rw [fromInner_right]))

private lemma cont_jac (i k : ι) :
    ContinuousOn (j.jac i k) ((j.e i).source ∩ (j.e k).source) := by
  let D := (j.e i).target ∩ (j.e i).symm ⁻¹' (j.e k).source
  have hD : IsOpen D := (j.e i).symm.isOpen_inter_preimage (j.e k).open_source
  have hd : DifferentiableOn ℂ (fun z => j.e k ((j.e i).symm z)) D := by
    intro z hz
    have h := j.compatible i k _ ((j.e i).map_target hz.1) hz.2
    rw [(j.e i).right_inv hz.1] at h
    exact h.differentiableWithinAt
  apply (hd.deriv hD).continuousOn.comp ((j.e i).continuousOn.mono inter_subset_left)
  intro x hx
  exact ⟨(j.e i).map_source hx.1,by
    change (j.e i).symm (j.e i x) ∈ (j.e k).source
    rw [(j.e i).left_inv hx.1]
    exact hx.2⟩


private lemma transfer_continuous (P : Principal C j Y) (b : Bool) (i k : ι)
    (x : X) (hi : x ∈ (j.e i).source) (hk : x ∈ (j.e k).source)
    (f : X → (Fin n → ℂ)) (hf : ContinuousAt f x) :
    ContinuousAt (fun y => transfer P b i k y (f y)) x := by
  have hJ : ContinuousAt (fun y => j.jac i k y) x :=
    (cont_jac i k).continuousAt (((j.e i).open_source.inter (j.e k).open_source).mem_nhds ⟨hi,hk⟩)
  have hb : ContinuousAt (fun y => weight b (j.jac i k y)) x := by
    cases b
    · exact hJ.star
    · exact hJ
  have hg (l : Fin n) :
      ContinuousAt (fun y => C.B.equivFun (P.adjoint.g i k y (C.B l))) x := by
    apply continuousAt_pi.mpr
    intro m
    let ℓ := (LinearMap.proj m : (Fin n → ℂ) →ₗ[ℂ] ℂ).comp C.B.equivFun.toLinearMap
    have hn := (P.adjoint.hol i k x hi hk (C.B l) ℓ).continuousAt.comp ((j.e i).continuousAt hi)
    apply hn.congr_of_eventuallyEq
    filter_upwards [(j.e i).open_source.mem_nhds hi] with y hy
    simp only [Function.comp_apply,(j.e i).left_inv hy]
    rfl
  have hsum (A : Finset (Fin n)) :
      ContinuousAt (fun y => ∑ l ∈ A, f y l • C.B.equivFun (P.adjoint.g i k y (C.B l))) x := by
    classical
    induction A using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using
        (continuousAt_const : ContinuousAt (fun _ : X => (0 : Fin n → ℂ)) x)
    | @insert l A hl ih =>
      simp only [Finset.sum_insert hl]
      exact ((continuousAt_pi.mp hf l).smul (hg l)).add ih
  apply (hb.smul (hsum Finset.univ)).congr_of_eventuallyEq
  filter_upwards with y
  change weight b (j.jac i k y) • C.B.equivFun (P.adjoint.g i k y (C.B.equivFun.symm (f y))) = _
  rw [Module.Basis.equivFun_symm_apply,map_sum,map_sum]
  simp only [map_smul]
  rfl

theorem value_continuous (P : Principal C j Y) (hs : Covers s) (b : Bool) (i : ι)
    (v : Space P s) : ContinuousOn (fun z => value P hs b i z v) (j.e i).target := by
  have h (x : X) (hi : x ∈ (j.e i).source) :
      ContinuousAt (fun y => value P hs b i (j.e i y) v) x := by
    obtain ⟨d,hd⟩ := hs x
    have hk := ((value_inner P hs d b v).continuousAt
      (isOpen_ball.mem_nhds hd.2)).comp ((j.e d.val.i).continuousAt hd.1)
    apply (transfer_continuous P b i d.val.i x hi hd.1 _ hk).congr_of_eventuallyEq
    filter_upwards [(j.e i).open_source.mem_nhds hi,
      (j.e d.val.i).open_source.mem_nhds hd.1] with y hy hz
    rw [value_glue P hs b i d.val.i y hy hz]
    rfl
  intro z hz
  apply ContinuousAt.continuousWithinAt
  apply ((h _ ((j.e i).map_target hz)).comp ((j.e i).symm.continuousAt hz)).congr_of_eventuallyEq
  filter_upwards [(j.e i).open_target.mem_nhds hz] with w hw
  simp only [Function.comp_apply,(j.e i).right_inv hw]

end ComplexFiberBundle.Geometry.HodgeVariation.HiggsHilbert
end
