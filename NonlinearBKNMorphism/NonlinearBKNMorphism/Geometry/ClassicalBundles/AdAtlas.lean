import NonlinearBKNMorphism.Geometry.ClassicalBundles.AdFirstOrder
import NonlinearBKNMorphism.Geometry.ClassicalBundles.VectorTotal

/-!
# A smooth vector bundle atlas for the adjoint bundle

All principal frames are used as indices. The transition functions
are the adjoints of the changes of section. Evaluation at the preferred
frame identifies the equivariant-function model with the atlas fiber.
-/

noncomputable section

open Filter Set
open scoped Topology Manifold ContDiff
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.AssociatedHiggs
open NzLean.DifferentialGeometry.Lemma232 NzLean.ComplexGeometry.AssociatedBundle


namespace NonlinearBKNMorphism.ClassicalBundles.Principal

universe u

variable {G S : ComplexManifold.{u}} [Group G.carrier]
  {P E : Type u} [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
  [rG : NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P] [ChartedSpace E P]
  (D : NzLean.ComplexGeometry.AssociatedBundle.Principal S G P E)

open NonlinearBKNMorphism.Subfibrations
open NonlinearBKNMorphism.Subfibrations.Associated

local notation "B" => 𝓘(ℝ,S.model)
local notation "J" => 𝓘(ℝ,E)
local notation "K" => 𝓘(ℝ,G.model)
local notation "L" => ModelWithCorners.prod B K
local notation "C" => 𝓘(ℂ,G.model)

open ComplexFiberBundle.Geometry.HarmonicMetrics
open NonlinearBKNMorphism.Dolbeault
open NzLean.NonlinearHarmonicMetrics.Lemma54

local notation "W" => (G.model →L[ℂ] G.model)

include D in
set_option maxHeartbeats 800000 in
theorem localAd_smooth : ContMDiff K 𝓘(ℝ,W) ∞ (localAd G) := by
  let _ := principalLieGroup D
  apply smooth_of_complex
  apply holomorphic_smooth
  intro g
  let f := fun z : G.carrier => z⁻¹ * g
  have hf : ContMDiffAt C C ∞ f g := contMDiffAt_id.inv.mul contMDiffAt_const
  have hfg : f g = 1 := inv_mul_cancel _
  have hc : MDifferentiableAt C C (centered G 1) (f g) := by
    rw [hfg]
    have d := (mdifferentiable_chart (I := C) (1 : G.carrier)).mdifferentiableAt
      (mem_chart_source G.model _)
    exact d.sub mdifferentiableAt_const
  have hd : MDifferentiableAt C 𝓘(ℂ,W)
      (fun z => adjointD G (fromCenter G 1 z)⁻¹) (centered G 1 (f g)) := by
    rw [hfg,centered_self]
    exact (adjointD_inv_diff G).mdifferentiableAt
  let m := ContinuousLinearMap.compL ℂ G.model G.model G.model (adjointD G g)
  have h := hd.comp g (hc.comp g (hf.mdifferentiableAt (by simp)))
  refine (m.differentiableAt.mdifferentiableAt.comp g h).congr_of_eventuallyEq ?_
  have hs : f g ∈ (chartAt G.model (1 : G.carrier)).source := by
    rw [hfg]
    exact mem_chart_source _ _
  filter_upwards [hf.continuousAt.eventually
    ((chartAt G.model (1 : G.carrier)).open_source.eventually_mem hs)] with z hz
  change localAd G z = (adjointD G g).comp (adjointD G (fromCenter G 1 (centered G 1 (f z)))⁻¹)
  rw [localAd_eq_adjointD,fromCenter_centered G 1 (f z) hz,← adjointD_mul]
  simp [f]

abbrev AllFrames := Σ s : S.carrier, Frame D s

def adChange (i j : AllFrames D) (s : S.carrier) : W :=
  localAd G (j.2.coord (i.2.sec s))

theorem adChange_smooth (i j : AllFrames D) :
    ContMDiffOn B 𝓘(ℝ,W) ∞ (adChange D i j) (i.2.dom ∩ j.2.dom) := by
  apply (localAd_smooth D).comp_contMDiffOn
  apply j.2.smooth_coord.comp (i.2.smooth_sec.mono inter_subset_left)
  intro t ht
  change D.proj (i.2.sec t) ∈ j.2.dom
  rw [i.2.over t ht.1]
  exact ht.2

def atFrame (i : AllFrames D) (s : S.carrier) (hi : s ∈ i.2.dom) : FiberPoint D s :=
  ⟨i.2.sec s,i.2.over _ hi⟩

theorem adChange_eval (i j : AllFrames D) (s : S.carrier)
    (hi : s ∈ i.2.dom) (hj : s ∈ j.2.dom) (x : adFiber D s) :
    adChange D i j s (adEval D (atFrame D i s hi) x) = adEval D (atFrame D j s hj) x := by
  let _ := principalLieGroup D
  let g := j.2.coord (i.2.sec s)
  have h : move D (atFrame D j s hj) g = atFrame D i s hi :=
    based_move D (atBase D j.1 j.2 s hj) (atFrame D i s hi)
  have e := x.property (atFrame D j s hj) g
  rw [h] at e
  change localAd G g (x.val (atFrame D i s hi)) = x.val (atFrame D j s hj)
  rw [e,← ContinuousLinearMap.comp_apply,← localAd_mul,mul_inv_cancel,
    localAd_eq_adjointD,adjointD_one]
  rfl

def adAtlas : Vector.Atlas S.model S.carrier G.model (AllFrames D) where
  baseSet i := i.2.dom
  isOpen_baseSet i := i.2.open_dom
  indexAt s := ⟨s,(D.charts s).some⟩
  mem_baseSet_at s := (D.charts s).some.mem
  coordChange := adChange D
  continuousOn_coordChange i j := (adChange_smooth D i j).continuousOn
  smooth := by
    have hr : NormedSpace.restrictScalars ℝ ℂ G.model = rG := by
      apply NormedSpace.ext
      funext t y
      exact IsScalarTower.algebraMap_smul ℂ t y
    subst rG
    exact adChange_smooth D
  coordChange_self i s hi v := by
    obtain ⟨x,rfl⟩ := (adEval D (atFrame D i s hi)).surjective v
    exact adChange_eval D i i s hi hi x
  coordChange_comp i j k s h v := by
    obtain ⟨x,rfl⟩ := (adEval D (atFrame D i s h.1.1)).surjective v
    rw [adChange_eval D i j s h.1.1 h.1.2,adChange_eval D j k s h.1.2 h.2,
      adChange_eval D i k s h.1.1 h.2]

def adCoordinates (s : S.carrier) : adFiber D s ≃ₗ[ℂ] G.model :=
  adEval D (based D s (D.charts s).some)

theorem frame_adCoordinates (i : AllFrames D) (s : S.carrier) (hi : s ∈ i.2.dom)
    (x : adFiber D s) :
    (adAtlas D).frame i s (adCoordinates D s x) = adEval D (atFrame D i s hi) x :=
  adChange_eval D ⟨s,(D.charts s).some⟩ i s (D.charts s).some.mem hi x

theorem frame_adClass (s : S.carrier) (i : Frame D s) (a : G.model) :
    (adAtlas D).frame ⟨s,i⟩ s (adCoordinates D s (adClass D (based D s i) a)) = a :=
  (frame_adCoordinates D ⟨s,i⟩ s i.mem _).trans (adClass_at D _ a)

end NonlinearBKNMorphism.ClassicalBundles.Principal
