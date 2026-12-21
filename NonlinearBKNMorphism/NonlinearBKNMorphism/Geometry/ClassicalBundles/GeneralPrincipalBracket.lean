import NonlinearBKNMorphism.Geometry.ClassicalBundles.GeneralPrincipalFrame

/-!
# Independence of the principal Lie bracket from exponential coordinates

The exponential frame uses a new chart with identity differential at
the origin. Naturality of the bracket identifies it with the one in
the original group atlas.
-/

noncomputable section

open Filter Set VectorField
open scoped Topology Manifold ContDiff
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.AssociatedHiggs
open NzLean.DifferentialGeometry.Lemma232 NzLean.ComplexGeometry.AssociatedBundle
open NonlinearBKNMorphism.Linearization

namespace NonlinearBKNMorphism.ClassicalBundles.Principal

universe u

variable {G S : ComplexManifold.{u}} [Group G.carrier]
  {P E : Type u} [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
  [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P] [ChartedSpace E P]
  (D : NzLean.ComplexGeometry.AssociatedBundle.Principal S G P E)

open NonlinearBKNMorphism.Subfibrations
local notation "C" => 𝓘(ℂ,G.model)



namespace Exponential
variable (q : Exponential G)

omit [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model] in
theorem logarithm_zero : q.logarithm 0 = 0 := by
  rw [logarithm,decode_zero,q.log_one]

omit [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model] in
private theorem decode_tendsto :
    Tendsto (decode G 1) (𝓝 0) (𝓝 1) := by
  simpa only [decode_zero] using
    (show MDifferentiableAt C C (decode G 1) 0 from
      (identityPatch G).hol_back (zero_mem_centeredTarget G 1)).continuousAt.tendsto

omit [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model] in
theorem original_logarithm : q.original ∘ q.logarithm =ᶠ[𝓝 0] id := by
  have hd := decode_tendsto (G := G)
  filter_upwards [hd.eventually (q.e.open_target.eventually_mem q.one_mem),
    (centeredTarget_open G 1).eventually_mem (zero_mem_centeredTarget G 1)] with z hz hy
  change encode G 1 (q.e (q.e.symm (decode G 1 z))) = z
  rw [q.e.right_inv hz,encode_decode G hy]

omit [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model] in
theorem logarithm_smooth : ContDiffAt ℂ 2 q.logarithm 0 := by
  have hd := decode_tendsto (G := G)
  have h : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ q.logarithm z := by
    filter_upwards [hd.eventually q.inv,
      (centeredTarget_open G 1).eventually_mem (zero_mem_centeredTarget G 1)] with z hz hy
    exact mdifferentiableAt_iff_differentiableAt.mp
      (hz.comp z (show MDifferentiableAt C C (decode G 1) z from
        (identityPatch G).hol_back hy))
  obtain ⟨U,hU,ho,hz⟩ := mem_nhds_iff.mp h
  have hu : DifferentiableOn ℂ q.logarithm U := fun _ hx => (hU hx).differentiableWithinAt
  let _ := FiniteDimensional.completeSpace ℂ G.model
  exact (MultiComplexRegularity.differentiableOn_analyticOnNhd ho hu _ hz).contDiffAt

omit [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model] in
theorem logarithm_velocity :
    HasFDerivAt q.logarithm (ContinuousLinearMap.id ℂ G.model) 0 := by
  have h := (q.logarithm_smooth.differentiableAt (by decide)).hasFDerivAt
  have h' : HasFDerivAt q.original (ContinuousLinearMap.id ℂ G.model) (q.logarithm 0) :=
    by rw [q.logarithm_zero]; exact q.original_velocity
  have he := (h'.comp 0 h).unique
    ((hasFDerivAt_id (𝕜 := ℂ) _).congr_of_eventuallyEq q.original_logarithm)
  have hv : fderiv ℂ q.logarithm 0 = ContinuousLinearMap.id ℂ G.model := he
  rwa [hv] at h

theorem related (hm : HolomorphicAction G G) (a : G.model) :
    (fun z => fderiv ℂ q.logarithm z (fundamental (localAction G G 1) z a)) =ᶠ[𝓝 0]
      invariant (q.frame hm) a ∘ q.logarithm := by
  have ht : Tendsto q.logarithm (𝓝 0) (𝓝 0) := by
    simpa only [q.logarithm_zero] using q.logarithm_velocity.continuousAt.tendsto
  filter_upwards [ht.eventually (q.field hm a),q.original_logarithm] with z hz hy
  change q.original (q.logarithm z) = z at hy
  unfold transport at hz
  rw [hy] at hz
  exact hz

end Exponential


/-- Lie brackets in the principal frame and the original structure
group coordinates agree. The comparison uses the differential of
the exponential at the identity, with no radial condition imposed on
the original chart. -/
theorem exponential_bracket (a b : G.model) :
    bracket (exponentialFrame D) a b = algebraBracket (multiplicationChart G) a b := by
  let q := exponential D
  let m := localAction G G 1
  let c := exponentialFrame D
  have hm : ContDiffAt ℂ 2 m (0,0) := by
    obtain ⟨U,hU,ho,h₀⟩ := mem_nhds_iff.mp
      (actionNear G G D.holMul 1 0 (zero_mem_centeredTarget G 1))
    have hu : DifferentiableOn ℂ m U := fun _ hx => (hU hx).differentiableWithinAt
    let _ := FiniteDimensional.completeSpace ℂ G.model
    exact (MultiComplexRegularity.differentiableOn_analyticOnNhd ho hu _ h₀).contDiffAt
  have hs (a : G.model) : DifferentiableAt ℂ (fun z => fundamental m z a) 0 :=
    fundamental_fixed_differentiableAt m 0 a hm
  have hi (a : G.model) : DifferentiableAt ℂ (invariant c a) (q.logarithm 0) := by
    rw [q.logarithm_zero]
    exact invariant_smooth c a
  have he := SemisimpleEnergy.lieBracket_related 0 q.logarithm_smooth
    (hs a) (hs b) (hi a) (hi b) (q.related D.holMul a) (q.related D.holMul b)
  rw [q.logarithm_velocity.fderiv,ContinuousLinearMap.id_apply,q.logarithm_zero] at he
  have hneg : lieBracket ℂ (invariant c a) (invariant c b) 0 = -bracket c a b :=
    actionBracket_eq_neg_left c.mul c.smooth c.left c.right a b
  rw [hneg] at he
  change bracket c a b = -(fderiv ℂ (-fun z => fundamental m z b) 0 (-fundamental m 0 a) -
    fderiv ℂ (-fun z => fundamental m z a) 0 (-fundamental m 0 b))
  rw [(hs b).hasFDerivAt.neg.fderiv,(hs a).hasFDerivAt.neg.fderiv]
  simp only [neg_apply, map_neg, neg_neg]
  rw [lieBracket_eq] at he
  exact neg_eq_iff_eq_neg.mp he.symm


variable (A : PrincipalConnection D) (s : S.carrier) (i : Frame D s)

/-- Lemma 2.36, with the bracket used for arbitrary associated actions. -/
theorem principal_ad_pullback (p : Bool) (v : S.model) (W : S.model → G.model) :
    pullbackD p 0 (fun y => expCoefficient D A s i p v y.2)
      (fun _ => 0) v W 0 =
      delta p W 0 v + (2 : ℂ)⁻¹ • algebraBracket (multiplicationChart G)
        (formCoefficient D A s i p v) (W 0) := by
  rw [exponential_pullback,exponential_bracket]

/-- Lemma 2.37, with the same coordinate-independent Lie bracket. -/
theorem principal_ad_linearHiggs (a b : G.model) :
    linearHiggs 0 (fun y : S.model × G.model => expHiggs D s i a y.2)
      (fun _ => 0) 0 b =
        (2 : ℂ)⁻¹ • algebraBracket (multiplicationChart G) a b := by
  rw [exponential_linearHiggs,exponential_bracket]

theorem principal_action_bracket {Y : ComplexManifold.{u}}
    [NormedSpace ℝ Y.model] [IsScalarTower ℝ ℂ Y.model] [MulAction G.carrier Y.carrier]
    (h : HolomorphicAction G Y) (j : Patch Y) (z : Y.model) (hz : z ∈ j.window)
    (a b : G.model) :
    fieldBracket (fun w => tau (actionChart G Y j) w a)
      (fun w => tau (actionChart G Y j) w b) z =
      tau (actionChart G Y j) z (bracket (exponentialFrame D) a b) := by
  rw [chart_bracket (principal_lieCharts D) (actionCharts_of_joint (G := G) (Y := Y) h)
    j z hz,exponential_bracket]

end NonlinearBKNMorphism.ClassicalBundles.Principal
