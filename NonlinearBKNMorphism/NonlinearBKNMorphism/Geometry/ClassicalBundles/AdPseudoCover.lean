import NonlinearBKNMorphism.Geometry.ClassicalBundles.AdHiggsCover

/-!
# Principal comparisons for the data of the associated-bundle theorem

The complex principal connection need only induce the given principal
Dolbeault operator. The Higgs lift and both germ identities follow in
the chosen cover, so the descended pseudo-curvature needs no hypotheses
on coordinate derivatives.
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
  [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P] [ChartedSpace E P]
  (D : NzLean.ComplexGeometry.AssociatedBundle.Principal S G P E)

open NonlinearBKNMorphism.Subfibrations
open NonlinearBKNMorphism.Subfibrations.Associated

local notation "B" => 𝓘(ℝ,S.model)
local notation "J" => 𝓘(ℝ,E)
local notation "K" => 𝓘(ℝ,G.model)
local notation "L" => ModelWithCorners.prod B K
local notation "C" => 𝓘(ℂ,G.model)

open NzLean.NonlinearHarmonicMetrics.Lemma54

attribute [local instance] baseReal

variable (Ω : PrincipalConnection D) (s : S.carrier) (i : Frame D s)

private theorem centered_section :
    (chartAt E (i.sec s)).symm ∘ (frameGauge D s i).coord =ᶠ[𝓝 0]
      i.sec ∘ decode S s := by
  have ht : Tendsto (decode S s) (𝓝 0) (𝓝 s) := by
    simpa only [decode_zero] using
      (decode_hol S (zero_mem_centeredTarget S s)).continuousAt.tendsto
  have hs := i.smooth_sec.continuousOn.continuousAt (i.open_dom.mem_nhds i.mem)
  filter_upwards [ht.eventually (hs.eventually
    ((chartAt E (i.sec s)).open_source.eventually_mem (mem_chart_source _ _)))] with z hz
  exact (chartAt E (i.sec s)).left_inv hz

set_option maxHeartbeats 800000 in
theorem frameGauge_near : ∀ᶠ z in 𝓝 (0 : S.model), ∀ v : S.model,
    potential D Ω (frameGauge D s i) z v = Ω.omega (i.sec (decode S s z))
      (mfderiv B J i.sec (decode S s z) (baseVector S s z v)) := by
  let _ := D.smoothTotal
  let e := chartAt E (i.sec s)
  let w := (frameGauge D s i).coord
  have ht : Tendsto (decode S s) (𝓝 0) (𝓝 s) := by
    simpa only [decode_zero] using
      (decode_hol S (zero_mem_centeredTarget S s)).continuousAt.tendsto
  have hw : ∀ᶠ z in 𝓝 (0 : S.model), ContDiffAt ℝ ∞ w z := (frameGauge D s i).smooth
  have hm : w 0 ∈ e.target := (frameGauge D s i).target_mem
  filter_upwards [ht.eventually (i.open_dom.eventually_mem i.mem),hw,
    hw.self_of_nhds.continuousAt.eventually (e.open_target.eventually_mem hm),
    eventually_eventually_nhds.mpr (centered_section D s i),
    (centeredTarget_open S s).eventually_mem (zero_mem_centeredTarget S s)]
    with z hz h₀ h₁ he hb
  have h₂ : MDifferentiableAt B B (chartAt S.model s).symm (z + chartAt S.model s s) :=
    (mdifferentiable_chart (I := B) s).symm.mdifferentiableAt hb
  have h₃ : DifferentiableAt ℝ (fun y : S.model => y + chartAt S.model s s) z :=
    differentiableAt_id.add_const _
  have hd : MDifferentiableAt B B (decode S s) z := h₂.comp z h₃.mdifferentiableAt
  have hs := (i.smooth_sec.contMDiffAt (i.open_dom.mem_nhds hz)).mdifferentiableAt (by simp)
  have h₄ := (hs.hasMFDerivAt.comp z hd.hasMFDerivAt).congr_of_eventuallyEq he
  have ht' : MDifferentiableAt J J e.symm (w z) :=
    (mdifferentiable_chart (I := J) (i.sec s)).symm.mdifferentiableAt h₁
  have h₅ := ht'.hasMFDerivAt.comp z (h₀.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt
  have hh : e.symm (w z) = i.sec (decode S s z) := he.self_of_nhds
  intro v
  have hv := DFunLike.congr_fun (h₅.mfderiv.symm.trans h₄.mfderiv) v
  change (Ω.omega (e.symm (w z)) : E →L[ℝ] G.model)
    ((mfderiv J J e.symm (w z) : E →L[ℝ] E) (fderiv ℝ w z v)) = _
  rw [hh]
  exact congrArg (Ω.omega (i.sec (decode S s z)))
    (hv.trans (congrArg (mfderiv B J i.sec (decode S s z)) (decode_real_complex s hb v)))

variable (F : PrincipalCover D) (A : PrincipalDolbeault D F) (H : AdjointHiggsField D F)

def InducesDolbeault : Prop :=
  ∀ r t (ht : t ∈ (F r).dom) v,
    formCoefficient D Ω t (atBase D r (F r) t ht) false v = A.B r t v

theorem cover_dolbeault_germ (h : InducesDolbeault D Ω F A) (v : S.model) :
    pseudo02Coeff D Ω s (F s) v =ᶠ[𝓝 0] form01 S G A.B s s v := by
  have ht : Tendsto (decode S s) (𝓝 0) (𝓝 s) := by
    simpa only [decode_zero] using
      (decode_hol S (zero_mem_centeredTarget S s)).continuousAt.tendsto
  filter_upwards [ht.eventually ((F s).open_dom.eventually_mem (F s).mem),
    frameGauge_near D Ω s (F s)] with z hz he
  unfold pseudo02Coeff component
  have hi : baseVector S s z (Complex.I • v) = Complex.I • baseVector S s z v :=
    map_smul (mfderiv 𝓘(ℂ,S.model) 𝓘(ℂ,S.model) (fromCenter S s) z) Complex.I v
  rw [he,he,hi]
  exact h s _ hz (baseVector S s z v)

theorem ad_pseudo_of_principal (hG : HolomorphicProduct G) (h : InducesDolbeault D Ω F A)
    (v w : S.model) :
    adPseudoValue D Ω s (F s) (coverHiggs D F H) v w =
      quotientAd D s (NzLean.NonlinearHarmonicMetrics.Lemma54.principalPseudoCurvature
        D hG F A H s v w) :=
  ad_pseudo_descent D Ω s (coverHiggs D F H) hG F A H
    (cover_dolbeault_germ D Ω s F A h) (cover_higgs_germ D F H s) v w

end NonlinearBKNMorphism.ClassicalBundles.Principal
