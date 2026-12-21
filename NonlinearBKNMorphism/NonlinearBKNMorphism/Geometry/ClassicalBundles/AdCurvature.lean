import NonlinearBKNMorphism.Geometry.ClassicalBundles.PrincipalFrameGauge

/-!
# Curvature and pseudo-curvature in the adjoint fiber

Alternating the pullback connection recovers all three type components
of principal curvature in the gauge of the chosen section. The same
alternation with its Higgs linearization computes the mixed and pure
holomorphic components of pseudo-curvature.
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

variable (Ω : PrincipalConnection D) (s : S.carrier) (i : Frame D s)

theorem eval_adClass (a : G.model) :
    adEval D (based D s i) (adClass D (based D s i) a) = a :=
  adClass_at D _ _

theorem adBracket_alternate (a b : adFiber D s) :
    (2 : ℂ)⁻¹ • adBracket D a b - (2 : ℂ)⁻¹ • adBracket D b a = adBracket D a b := by
  let p := based D s (D.charts s).some
  apply (adEval D p).injective
  rw [map_sub,map_smul,map_smul,eval_adBracket,eval_adBracket]
  simpa only [principalLinearizedHiggs,exponential_bracket] using
    alternated_linearization (exponentialFrame D) (adEval D p a) (adEval D p b)

/-- A component of the connection 1-form in the frame of the principal section. -/
def connectionComponent (p : Bool) (v : S.model) : AdSection D := fun t =>
  (adCoordinates D t).symm ((adAtlas D).unframe ⟨s,i⟩ t
    (component (potential D Ω (frameGauge D s i)) p v (encode S s t)))

theorem connectionComponent_germ (p : Bool) (v : S.model) :
    adModel D s i (connectionComponent D Ω s i p v) =ᶠ[𝓝 0]
      component (potential D Ω (frameGauge D s i)) p v := by
  have ht : Tendsto (decode S s) (𝓝 0) (𝓝 s) := by
    simpa only [decode_zero] using
      (decode_hol S (zero_mem_centeredTarget S s)).continuousAt.tendsto
  filter_upwards [ht.eventually (i.open_dom.eventually_mem i.mem),
    (centeredTarget_open S s).eventually_mem (zero_mem_centeredTarget S s)] with z hz he
  let t := decode S s z
  let A := component (potential D Ω (frameGauge D s i)) p v
  have h : t ∈ (adAtlas D).baseSet ⟨s,i⟩ := hz
  change (adAtlas D).frame ⟨s,i⟩ t
    (adCoordinates D t ((adCoordinates D t).symm ((adAtlas D).unframe ⟨s,i⟩ t
      (A (encode S s t))))) = A z
  rw [LinearEquiv.apply_symm_apply,(adAtlas D).frame_unframe h]
  exact congrArg A (encode_decode S he)

theorem connectionComponent_at (p : Bool) (v : S.model) :
    connectionComponent D Ω s i p v s =
      adClass D (based D s i) (formCoefficient D Ω s i p v) := by
  apply (adEval D (based D s i)).injective
  rw [← adModel_zero,eval_adClass,(connectionComponent_germ D Ω s i p v).self_of_nhds,
    frameGauge_component]

def nablaAd (p : Bool) (v : S.model) (U : AdSection D) : adFiber D s :=
  iotaSection D s i (verticalPullback D Ω s i p v (inverseSection D s i U))

def thetaAd (T : InvariantHiggs D) (v : S.model) (u : adFiber D s) : adFiber D s :=
  iotaSection D s i (verticalLinearHiggs D s i T v ((iotaSection D s i).symm u))

theorem nablaAd_component (p q : Bool) (v w : S.model) :
    nablaAd D Ω s i p v (connectionComponent D Ω s i q w) =
      adClass D (based D s i)
        (delta p (component (potential D Ω (frameGauge D s i)) q w) 0 v) +
      (2 : ℂ)⁻¹ • adBracket D
        (adClass D (based D s i) (formCoefficient D Ω s i p v))
        (adClass D (based D s i) (formCoefficient D Ω s i q w)) := by
  unfold nablaAd
  rw [ad_pullback,connectionComponent_at,adDifferential]
  unfold delta
  rw [(connectionComponent_germ D Ω s i q w).fderiv_eq (𝕜 := ℝ)]

/-- Both pure components and the mixed component evaluated in argument order. -/
theorem ad_curvature (p q : Bool) (v w : S.model) :
    nablaAd D Ω s i p v (connectionComponent D Ω s i q w) -
    nablaAd D Ω s i q w (connectionComponent D Ω s i p v) =
    adClass D (based D s i) (NzLean.DifferentialGeometry.Lemma232.principalCurvature
      D Ω p q (frameGauge D s i) v w) := by
  rw [nablaAd_component,nablaAd_component,add_sub_add_comm,adBracket_alternate]
  apply (adEval D (based D s i)).injective
  rw [map_add,map_sub,eval_adBracket,eval_adClass,eval_adClass,eval_adClass,
    eval_adClass,eval_adClass]
  change _ = principalLocal (multiplicationChart G) (potential D Ω (frameGauge D s i))
    p q 0 v w
  unfold principalLocal
  rw [frameGauge_component,frameGauge_component]

/-- Extend the holomorphic argument by the constant direction in the based chart. -/
def higgsComponent (T : InvariantHiggs D) (w : S.model) : AdSection D := fun t =>
  toAdForm D T t (mfderiv B B (decode S s) (encode S s t) w)

theorem higgsComponent_at (T : InvariantHiggs D) (w : S.model) :
    higgsComponent D s T w s = toAdForm D T s w := by
  unfold higgsComponent
  have h : encode S s s = 0 := sub_self _
  rw [h]
  exact congrArg (toAdForm D T s) (DFunLike.congr_fun (decode_deriv s).mfderiv w)

/-- Argument order (0,1), (1,0). -/
theorem ad_pseudo_mixed (T : InvariantHiggs D) (v w : S.model) :
    nablaAd D Ω s i false v (higgsComponent D s T w) -
      thetaAd D s i T w (connectionComponent D Ω s i false v s) =
    adDifferential D s i false v (higgsComponent D s T w) +
      adBracket D (connectionComponent D Ω s i false v s) (toAdForm D T s w) := by
  unfold nablaAd thetaAd
  rw [ad_pullback,ad_linearHiggs,connectionComponent_at,higgsComponent_at,
    add_sub_assoc,adBracket_alternate]

theorem ad_pseudo_holomorphic (T : InvariantHiggs D) (v w : S.model) :
    thetaAd D s i T v (toAdForm D T s w) - thetaAd D s i T w (toAdForm D T s v) =
      adBracket D (toAdForm D T s v) (toAdForm D T s w) := by
  unfold thetaAd
  rw [ad_linearHiggs,ad_linearHiggs,adBracket_alternate]

end NonlinearBKNMorphism.ClassicalBundles.Principal
