import NonlinearBKNMorphism.Geometry.Correspondence.SimpsonLieFlat
import NonlinearBKNMorphism.Geometry.Correspondence.SimpsonAdjointBracket
import NonlinearBKNMorphism.Geometry.Correspondence.AdjointHolomorphic
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.FaithfulHiggsFunctor

/-! # The flat and mixed equations for the smooth germs of a harmonic reduction -/

noncomputable section
namespace ComplexFiberBundle.Geometry.HarmonicMetrics.HiggsGerms.Reduction

open Filter NonlinearHodge.PaperGeometry NonlinearBKNMorphism.Dolbeault
open NzLean.NonlinearHarmonicMetrics.Definition520
open NzLean.DifferentialGeometry.Lemma232 (algebraBracket)
open NzLean.NonlinearHarmonicMetrics.Lemma54 (unitProduct)
open scoped Manifold ContDiff Topology

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000

variable {B : KahlerBase.{0}} {X : ReductiveOfKahlerType B} (R : Reduction X)
  {b : B.S.carrier} {x : B.S.model} {τ : B.S.model → B.Paths} {α : OneForm B R.p.G}

/-- Every germ represented by the reduction is smooth and satisfies all three
Simpson equations on a common neighborhood. -/
theorem flat_of_represents (h : R.represents b x τ α) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ α y ∧
      GroupFlatAt (algebraBracket (unitProduct R.p.G)) (form01 α) y ∧
      (∀ u v, barD (fun z => form10 α z v) y u =
        algebraBracket (unitProduct R.p.G) (form01 α y u) (form10 α y v)) ∧
      ∀ u v, algebraBracket (unitProduct R.p.G) (form10 α y u) (form10 α y v) = 0 := by
  let _ := X.analyticAction R.p
  rcases h with ⟨hx,ht,a,ha,rfl⟩
  filter_upwards [(chartAt B.S.model b).open_target.eventually_mem hx,
      ht.eventually_nhds,ha.1.eventually_nhds,ha.2.eventually_nhds] with y hy ht' hs he
  have hα := R.regular y a hs
  obtain ⟨_,_,_,_,h02,h11,h20,_,_⟩ := ((R.sheets b y hy τ ht').2 a ⟨hs,he⟩).1
  refine ⟨hα, groupFlatAt_of_principal02 B.S R.p.G hα h02,
    barD_form10_of_principal11 B.S R.p.G hα h11, ?_⟩
  intro u v
  simpa only [flatT, form10, add_zero] using h20 u v

/-- A normalized local frame whose Higgs coefficient is holomorphic and commuting. -/
theorem solved_of_represents (h : R.represents b x τ α) :
    ∃ (g : B.S.model → R.p.G.carrier) (V : Set B.S.model), IsOpen V ∧ x ∈ V ∧ g x = 1 ∧
      ∀ z ∈ V, R.represents b z τ α ∧
        ContMDiffAt 𝓘(ℝ,B.S.model) 𝓘(ℝ,R.p.G.model) ∞ g z ∧
        (∀ v, barD (fun w => chartAt R.p.G.model 1 (g w * (g z)⁻¹)) z v = form01 α z v) ∧
        (∀ v, DifferentiableAt ℂ (fun w => localAd R.p.G (g w)⁻¹ (form10 α w v)) z) ∧
        ∀ u v, algebraBracket (unitProduct R.p.G)
          (localAd R.p.G (g z)⁻¹ (form10 α z u))
          (localAd R.p.G (g z)⁻¹ (form10 α z v)) = 0 := by
  let _ : LieGroup 𝓘(ℝ,R.p.G.model) ∞ R.p.G.carrier := R.p.realLie
  have hs := R.flat_of_represents h
  obtain ⟨g,W,hg,ho,hx,hd,he⟩ :=
    R.p.solved_at (A := form01 α) (hs.mono (fun _ hy => hy.2.1))
  have hp : ∀ᶠ y in 𝓝 x, R.represents b y τ α :=
    ((R.bundle R.regular).charts b x τ α h).2.2.1
  obtain ⟨V,hV,hVo,hxV⟩ := mem_nhds_iff.mp ((hp.and hs).and (ho.eventually_mem hx))
  refine ⟨g,V,hVo,hxV,hg,?_⟩
  intro z hz
  obtain ⟨⟨hr,hα,_,hm,hc⟩,hzW⟩ := hV hz
  have hdg := hd.contMDiffAt (ho.mem_nhds hzW)
  refine ⟨hr,hdg,he z hzW,?_,?_⟩
  · intro v
    apply differentiableAt_localAd_inv R.p.G hdg
      ((form10_smooth hα v).differentiableAt (by simp))
    intro u
    rw [he z hzW]
    exact hm u v
  · intro u v
    rw [← localAd_bracket, hc, map_zero]

end ComplexFiberBundle.Geometry.HarmonicMetrics.HiggsGerms.Reduction
