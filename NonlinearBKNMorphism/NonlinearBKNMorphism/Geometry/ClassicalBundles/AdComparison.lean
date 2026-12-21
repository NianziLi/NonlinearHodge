import NonlinearBKNMorphism.Geometry.ClassicalBundles.PrincipalExpFields
import NonlinearBKNMorphism.Geometry.Correspondence.SimpsonAdjointBracket

/-!
# Pullback and linearization in the adjoint bundle, Lemmas 2.36 and 2.37

A local section of the adjoint bundle is differentiated in the frame
coming from the chosen principal section. The Lie bracket of two adjoint
vectors is independent of the choice of representative. We compare both
operators with the pullback vertical bundle by the same map as in Lemma 2.35.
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

open NonlinearBKNMorphism.Linearization
open NonlinearBKNMorphism.Dolbeault

def adBracket {s : S.carrier} (a b : adFiber D s) : adFiber D s :=
  ⟨fun p => algebraBracket (multiplicationChart G) (a.val p) (b.val p),by
    let _ := principalLieGroup D
    intro p g
    dsimp only
    rw [a.property,b.property]
    exact (localAd_bracket G g⁻¹ (a.val p) (b.val p)).symm⟩

theorem eval_adBracket {s : S.carrier} (p : FiberPoint D s) (a b : adFiber D s) :
    adEval D p (adBracket D a b) =
      algebraBracket (multiplicationChart G) (adEval D p a) (adEval D p b) := rfl

variable (Ω : PrincipalConnection D) (s : S.carrier) (i : Frame D s)

theorem eval_iotaSection (w : verticalSpace D (i.sec s)) :
    adEval D (based D s i) (iotaSection D s i w) = (fundamentalEquiv D (i.sec s)).symm w :=
  LinearEquiv.apply_symm_apply _ _

theorem iotaSection_inverse (w : adFiber D s) :
    (fundamentalEquiv D (i.sec s)).symm ((iotaSection D s i).symm w) =
      adEval D (based D s i) w := by
  rw [← eval_iotaSection D s i,LinearEquiv.apply_symm_apply]

abbrev AdSection := ∀ t : S.carrier, adFiber D t

abbrev AlongSection := ∀ t : S.carrier, verticalSpace D (i.sec t)

def inverseSection (U : AdSection D) : AlongSection D s i :=
  fun t => fundamentalEquiv D (i.sec t)
    ((adAtlas D).frame ⟨s,i⟩ t (adCoordinates D t (U t)))

theorem inverseSection_at (U : AdSection D) (t : S.carrier) (ht : t ∈ i.dom) :
    inverseSection D s i U t = (iotaSection D t (atBase D s i t ht)).symm (U t) := by
  apply (fundamentalEquiv D (i.sec t)).symm.injective
  unfold inverseSection
  rw [LinearEquiv.symm_apply_apply]
  exact (frame_adCoordinates D ⟨s,i⟩ t ht (U t)).trans
    (iotaSection_inverse D _ (atBase D s i t ht) _).symm

def adModel (U : AdSection D) (z : S.model) : G.model :=
  let t := decode S s z
  (adAtlas D).frame ⟨s,i⟩ t (adCoordinates D t (U t))

def alongModel (U : AlongSection D s i) (z : S.model) : G.model :=
  let t := decode S s z
  (fundamentalEquiv D (i.sec t)).symm (U t)

theorem alongModel_germ (U : AdSection D) :
    alongModel D s i (inverseSection D s i U) =ᶠ[𝓝 0] adModel D s i U := by
  have ht : Tendsto (decode S s) (𝓝 0) (𝓝 s) := by
    simpa only [decode_zero] using
      (decode_hol S (zero_mem_centeredTarget S s)).continuousAt.tendsto
  filter_upwards [ht.eventually (i.open_dom.eventually_mem i.mem)] with z hz
  let t := decode S s z
  exact (congrArg (fundamentalEquiv D (i.sec t)).symm
    (inverseSection_at D s i U t hz)).trans
    ((iotaSection_inverse D t (atBase D s i t hz) (U t)).trans
      (frame_adCoordinates D ⟨s,i⟩ t hz (U t)).symm)

theorem adModel_zero (U : AdSection D) :
    adModel D s i U 0 = adEval D (based D s i) (U s) := by
  exact (congrArg (fun t => (adAtlas D).frame ⟨s,i⟩ t (adCoordinates D t (U t)))
    (decode_zero S s)).trans (frame_adCoordinates D ⟨s,i⟩ s i.mem (U s))

/-- The ordinary componentwise derivative in the frame induced by i. -/
def adDifferential (t : Bool) (v : S.model) (U : AdSection D) : adFiber D s :=
  adClass D (based D s i) (delta t (adModel D s i U) 0 v)

/-- The pullback connection with trivial vertical connection in the exponential frame. -/
def verticalPullback (t : Bool) (v : S.model) (U : AlongSection D s i) :
    verticalSpace D (i.sec s) :=
  fundamentalEquiv D (i.sec s)
    (pullbackD t 0 (fun y => expCoefficient D Ω s i t v y.2)
      (fun _ => 0) v (alongModel D s i U) 0)

theorem ad_pullback (t : Bool) (v : S.model) (U : AdSection D) :
    iotaSection D s i (verticalPullback D Ω s i t v (inverseSection D s i U)) =
      adDifferential D s i t v U +
        (2 : ℂ)⁻¹ • adBracket D (adClass D (based D s i) (formCoefficient D Ω s i t v)) (U s) := by
  have h := alongModel_germ D s i U
  have hd : delta t (alongModel D s i (inverseSection D s i U)) 0 v =
      delta t (adModel D s i U) 0 v := by
    unfold delta
    rw [h.fderiv_eq (𝕜 := ℝ)]
  apply (adEval D (based D s i)).injective
  rw [eval_iotaSection,verticalPullback,LinearEquiv.symm_apply_apply,principal_ad_pullback,
    hd,h.self_of_nhds,adModel_zero,map_add,map_smul,eval_adBracket]
  unfold adDifferential
  change _ = (adClass D _ _).val _ + _ • algebraBracket _ ((adClass D _ _).val _) _
  rw [adClass_at,adClass_at]

/-- The vertical linearization with the same choice of vertical connection. -/
def verticalLinearHiggs (T : InvariantHiggs D) (v : S.model) :
    verticalSpace D (i.sec s) →ₗ[ℂ] verticalSpace D (i.sec s) :=
  let e := fundamentalEquiv D (i.sec s)
  let H := linearHiggs 0
    (fun y : S.model × G.model => expHiggs D s i (higgsInFrame D s i T v) y.2)
    (fun _ => 0) 0
  e.toLinearMap.comp (H.toLinearMap.comp e.symm.toLinearMap)

theorem ad_linearHiggs (T : InvariantHiggs D) (v : S.model) (w : adFiber D s) :
    iotaSection D s i (verticalLinearHiggs D s i T v ((iotaSection D s i).symm w)) =
      (2 : ℂ)⁻¹ • adBracket D (toAdForm D T s v) w := by
  apply (adEval D (based D s i)).injective
  rw [eval_iotaSection,map_smul,eval_adBracket]
  simp only [verticalLinearHiggs,LinearMap.comp_apply,LinearEquiv.coe_coe,
    ContinuousLinearMap.coe_coe,LinearEquiv.symm_apply_apply,iotaSection_inverse]
  exact principal_ad_linearHiggs D s i (higgsInFrame D s i T v) _

end NonlinearBKNMorphism.ClassicalBundles.Principal
