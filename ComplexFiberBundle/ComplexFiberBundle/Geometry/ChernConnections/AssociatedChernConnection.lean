import ComplexFiberBundle.Geometry.ChernConnections.AssociatedDolbeaultGraph
import ComplexFiberBundle.Geometry.ChernConnections.AssociatedBracketInCoordinates
import ComplexFiberBundle.Geometry.ChernConnections.AssociatedComplete

noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.ChernConnection
open NzLean.RelativelyKahlerFibrations.Lemma426
open NzLean.RelativelyKahlerFibrations.Definition411

namespace ComplexFiberBundle.Geometry.ChernConnections.Assoc423

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

variable {S H P Y X : ComplexManifold.{0}}
  [Group H.carrier] [MulAction H.carrier Y.carrier]
  {K J D R : Type}
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [Group J] [TopologicalSpace J] [ChartedSpace K J]
  [T2Space J] [SecondCountableTopology J] [IsManifold 𝓘(ℝ,K) ∞ J]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace R] [ChartedSpace D R]
  [T2Space R] [SecondCountableTopology R] [IsManifold 𝓘(ℝ,D) ∞ R]
  {π : PrincipalAtlas ℂ S.model H.model P.model S.carrier H.carrier P.carrier}
  {C : CompactLieInclusion H.model K H.carrier J}
  {i : ReductionAtlas π C D R}
  {Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier}

local notation "IS" => 𝓘(ℝ,S.model)
local notation "IY" => 𝓘(ℝ,Y.model)
local notation "IX" => 𝓘(ℝ,X.model)
local notation "IP" => (ModelWithCorners.prod IS IY)
local notation "TS" => (ModelWithCorners.tangent IS)
local notation "TY" => (ModelWithCorners.tangent IY)
local notation "TX" => (ModelWithCorners.tangent IX)
local notation "FJ" => 𝓘(ℝ,K)
local notation "IR" => 𝓘(ℝ,D)
local notation "FiberMetric" => KahlerMetric Y.model Y.carrier
local instance underlyingReal (M : ComplexManifold.{0}) :
    IsManifold 𝓘(ℝ,M.model) ∞ M.carrier := realManifold M

local notation "IA" => (ModelWithCorners.prod TS IY)
local notation "JY" => 𝓘(ℂ,Y.model)
local notation "HTY" => (ModelWithCorners.tangent JY)
open Complex ComplexConnections

omit [FiniteDimensional ℝ K] [T2Space J] [SecondCountableTopology J] [IsManifold 𝓘(ℝ,K) ∞ J]
    [FiniteDimensional ℝ D] [T2Space R] [SecondCountableTopology R] [IsManifold 𝓘(ℝ,D) ∞ R] in
/-- Nonempty fibres give the surjectivity used by Definition 4.1. -/
theorem projection_onto (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (i : ReductionAtlas π C D R) (hY : Nonempty Y.carrier) :
    Function.Surjective Q.f := by
  obtain ⟨y⟩ := hY
  intro s
  obtain ⟨F,hF⟩ := reduced_covers Q i s
  exact ⟨F.chart.map.symm (s,y), by rw [F.inv _ hF,Q.over,i.over,F.section_eq _ hF]⟩

omit [FiniteDimensional ℝ K] [T2Space J] [SecondCountableTopology J] [IsManifold 𝓘(ℝ,K) ∞ J]
    [FiniteDimensional ℝ D] [T2Space R] [SecondCountableTopology R] [IsManifold 𝓘(ℝ,D) ∞ R] in
theorem projection_onto_iff (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (i : ReductionAtlas π C D R) :
    Function.Surjective Q.f ↔ Nonempty Y.carrier ∨ IsEmpty S.carrier := by
  constructor
  · intro h
    rcases isEmpty_or_nonempty S.carrier with e|hS
    · exact Or.inr e
    let s := Classical.choice hS
    obtain ⟨x,_⟩ := h s
    obtain ⟨F,_⟩ := reduced_covers Q i s
    exact Or.inl ⟨(F.chart.map x).2⟩
  · rintro (h|h)
    · exact projection_onto Q i h
    · exact fun s => isEmptyElim s

section Comparison

variable (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (i : ReductionAtlas π C D R) (m : KahlerMetric Y.model Y.carrier) (hm : IsometricAction C m)
    (direct : Direct C Y) (onto : Function.Surjective Q.f)
    (A : PrincipalConnection π) (AK : PrincipalConnection i.bundle) (hA : IsUnitary i A AK)

def symmetries (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (m : KahlerMetric Y.model Y.carrier) (hm : IsometricAction C m) (direct : Direct C Y) :
    Symmetries m where
  space := LinearMap.range (tauK C Y)
  holomorphic a := (tauK_fields Q C m hm a).1
  killing a := (tauK_fields Q C m hm a).2
  direct := direct

def allSections :
    {u : UnitaryAtlas (unitaryCharts Q i m hm onto) (ReducedFrame Q i) //
      KCompatible (symmetries Q m hm direct) u} :=
  ⟨unitaryAtlas Q i m hm onto,fun F G => reduced_compatible F G⟩

/-- The canonical Dolbeault graph in all compact reduction frames. -/
def presentation :
    Canonical.Presented (symmetries Q m hm direct) (canonicalGraph X)
      (allSections Q i m hm direct onto) where
  operator F s := dolbeaultPart (F.velocity AK s)
  span_mem F := anti_mem F AK
  represents F := F.representsCanonical A AK hA

omit [FiniteDimensional ℝ K] [T2Space J] [SecondCountableTopology J] [IsManifold 𝓘(ℝ,K) ∞ J]
    [FiniteDimensional ℝ D] [T2Space R] [SecondCountableTopology R] [IsManifold 𝓘(ℝ,D) ∞ R] in
theorem presentation_real (F : ReducedFrame Q i) (s : S.carrier) (b : S.model) :
    (presentation Q i m hm direct onto A AK hA).atlas.realCoefficient (symmetries Q m hm direct).direct F s b = F.velocity AK s b :=
  real_from_anti F AK direct s b

omit [T2Space J] [SecondCountableTopology J] [IsManifold 𝓘(ℝ,K) ∞ J]
    [FiniteDimensional ℝ D] [T2Space R] [SecondCountableTopology R] in
theorem presentation_regular : (presentation Q i m hm direct onto A AK hA).Regular := by
  intro F
  apply (F.velocity_smooth m hm AK).congr
  intro t _
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  exact congrFun (presentation_real Q i m hm direct onto A AK hA F t.1.proj t.1.snd) t.2

omit [FiniteDimensional ℝ K] [T2Space J] [SecondCountableTopology J] [IsManifold 𝓘(ℝ,K) ∞ J]
    [FiniteDimensional ℝ D] [T2Space R] [SecondCountableTopology R] [IsManifold 𝓘(ℝ,D) ∞ R] in
theorem presentation_horizontal :
    (presentation Q i m hm direct onto A AK hA).horizontal = fun x b => (associatedFamily Q A x).val b := by
  funext x b
  obtain ⟨F,hF⟩ := reduced_covers Q i (Q.f x)
  have hx := (F.chart.source_iff x).mpr hF
  let d : X.model →L[ℝ] (S.model × Y.model) := mfderiv IX IP F.chart.map x
  have hd : Function.Injective d := (show Function.LeftInverse
    (show (S.model × Y.model) →L[ℝ] X.model from mfderiv IP IX F.chart.map.symm (F.chart.map x))
    d from F.chart.deriv_inverse_left hx).injective
  apply hd
  have e : d ((presentation Q i m hm direct onto A AK hA).horizontal x b) =
      (b,(presentation Q i m hm direct onto A AK hA).atlas.realCoefficient (symmetries Q m hm direct).direct F (Q.f x) b (F.chart.map x).2) :=
    (presentation Q i m hm direct onto A AK hA).atlas.horizontal_in_frame (symmetries Q m hm direct).direct F hx b
  rw [e,presentation_real]
  exact (F.associated_coordinates A AK hA x hx b).symm

omit [T2Space J] [SecondCountableTopology J] [IsManifold 𝓘(ℝ,K) ∞ J]
    [FiniteDimensional ℝ D] [T2Space R] [SecondCountableTopology R] in
include hA in
/-- Equality with the unique connection of Proposition 4.12 in every
atlas belonging to the library of reduced local sections. -/
theorem comparison {ι : Type*} (W : UnitaryAtlas (unitaryCharts Q i m hm onto) ι) :
    ∃ hw : KCompatible (symmetries Q m hm direct) W,
      Nonempty (Canonical.Presented (symmetries Q m hm direct) (canonicalGraph X) ⟨W,hw⟩) ∧
      ∀ (D' : Canonical.Presented (symmetries Q m hm direct) (canonicalGraph X) ⟨W,hw⟩),
        D'.SplitSmooth ∧ ∀ H', Canonical.IsChern D' H' ↔
          H' = fun x b => (associatedFamily Q A x).val b := by
  obtain ⟨_,hw,he⟩ := reduction_atlases Q i m hm onto (symmetries Q m hm direct) rfl (unitaryAtlas Q i m hm onto) W
  have hh := (presentation Q i m hm direct onto A AK hA).isChern (presentation_regular Q i m hm direct onto A AK hA)
  have h := presentation_horizontal Q i m hm direct onto A AK hA
  rw [h] at hh
  refine ⟨hw,(presentation Q i m hm direct onto A AK hA).represented (W := ⟨W,hw⟩) he,?_⟩
  intro D'
  have hj := ((presentation Q i m hm direct onto A AK hA).change D' he _).mp hh
  refine ⟨D'.split_iff.mpr ?_,fun H' => ⟨fun h' => h'.identified.trans hj.identified.symm,?_⟩⟩
  · apply D'.necessary
    rw [← hj.identified]
    exact hj.smooth
  · intro hz
    rw [hz]
    exact hj

end Comparison

local notation "TP" => ModelWithCorners.tangent IP

omit [T2Space J] [SecondCountableTopology J] [IsManifold 𝓘(ℝ,K) ∞ J]
    [FiniteDimensional ℝ D] [T2Space R] [SecondCountableTopology R] in
/-- The same horizontal splitting is smooth on the tangent pullback in
the precise sense used in Proposition 4.12, even without directness. -/
theorem associated_tangent_smooth
    (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (m : FiberMetric) (hm : IsometricAction C m)
    (A : PrincipalConnection π) (AK : PrincipalConnection i.bundle) (hA : IsUnitary i A AK) :
    Canonical.SmoothLift (E := X.model) (B := S.model) Q.f
      (fun x b => (associatedFamily Q A x).val b) := by
  intro M L N _ _ _ _ _ I₀ x b p hx hlift
  obtain ⟨a,ha⟩ := reduced_covers Q i (Q.f (x p))
  let F := a.chart
  have hi := (F.source_iff _).mpr ha
  let lift : M → TangentBundle IS S.carrier := fun q => ⟨Q.f (x q),b q⟩
  let pt : M → S.carrier × Y.carrier := fun q => F.map (x q)
  let eval : M → TangentBundle IS S.carrier × Y.carrier := fun q => (lift q,(pt q).2)
  let vel : TangentBundle IS S.carrier × Y.carrier → TangentBundle IY Y.carrier :=
    fun q => ⟨q.2,a.velocity AK q.1.proj q.1.snd q.2⟩
  let swap := (equivTangentBundleProd IS S.carrier IY Y.carrier).symm
  let T : M → TangentBundle IP (S.carrier × Y.carrier) :=
    fun q => swap (lift q,vel (eval q))
  let inverse := tangentMapWithin IP IX F.map.symm F.map.target
  have hpt : ContMDiffAt I₀ IP ∞ pt p :=
    (F.smooth.contMDiffAt (F.map.open_source.mem_nhds hi)).comp p hx
  have he : ContMDiffAt I₀ IA ∞ eval p := hlift.prodMk (contMDiffAt_snd.comp p hpt)
  have point (q : M) (hq : x q ∈ F.map.source) : ((lift q).proj,(pt q).2) = pt q :=
    Prod.ext (F.over _ hq).symm rfl
  have oo : IsOpen {q : TangentBundle IS S.carrier × Y.carrier |
      (q.1.proj,q.2) ∈ F.map.target} :=
    F.map.open_target.preimage (((FiberBundle.continuous_proj S.model (TangentSpace IS)).comp
      continuous_fst).prodMk continuous_snd)
  have hr : ContMDiffAt IA TY ∞ vel (eval p) :=
    (a.velocity_smooth m hm AK).contMDiffAt (oo.mem_nhds (show eval p ∈ _ from by
      show ((lift p).proj,(pt p).2) ∈ F.map.target
      rw [point p hi]
      exact F.map.map_source hi))
  have hT : ContMDiffAt I₀ TP ∞ T p :=
    ((contMDiff_equivTangentBundleProd_symm (n := ∞)).contMDiffAt).comp p
      (hlift.prodMk (hr.comp p he))
  have oo' : IsOpen (Bundle.TotalSpace.proj ⁻¹' F.map.target : Set (TangentBundle IP _)) :=
    F.map.open_target.preimage (FiberBundle.continuous_proj _ _)
  have htp : T p ∈ (Bundle.TotalSpace.proj ⁻¹' F.map.target : Set (TangentBundle IP _)) := by
    change ((lift p).proj,(pt p).2) ∈ F.map.target
    rw [point p hi]
    exact F.map.map_source hi
  have hF : ContMDiffAt TP TX ∞ inverse (T p) :=
    (F.inverse_smooth.contMDiffOn_tangentMapWithin (by simp) F.map.open_target.uniqueMDiffOn).contMDiffAt
      (oo'.mem_nhds htp)
  apply (hF.comp p hT).congr_of_eventuallyEq
  filter_upwards [hx.continuousAt.eventually_mem (F.map.open_source.mem_nhds hi)] with q hq
  have hbase : (inverse (T q)).proj = x q := by
    change F.map.symm ((lift q).proj,(pt q).2) = x q
    rw [point q hq]
    exact F.map.left_inv hq
  refine Bundle.TotalSpace.ext hbase.symm (heq_of_eq ?_)
  change (associatedFamily Q A (x q)).val (b q) =
    mfderivWithin IP IX F.map.symm F.map.target ((lift q).proj,(pt q).2)
      (b q,a.velocity AK (Q.f (x q)) (b q) (pt q).2)
  rw [point q hq,mfderivWithin_of_mem_nhds (F.map.open_target.mem_nhds (F.map.map_source hq))]
  have h := F.deriv_inverse_left hq ((associatedFamily Q A (x q)).val (b q))
  rw [a.associated_coordinates A AK hA _ hq] at h
  exact h.symm

omit [T2Space J] [SecondCountableTopology J] [IsManifold 𝓘(ℝ,K) ∞ J]
    [FiniteDimensional ℝ D] [T2Space R] [SecondCountableTopology R] in
theorem all_curvature20 (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (A : PrincipalConnection π) (AK : PrincipalConnection i.bundle) (hA : IsUnitary i A AK)
    (x : X.carrier) (b c : S.model) :
    component20 (S := S) (Y := X) (directBracket Q A x) b c = 0 := by
  obtain ⟨F,hF⟩ := reduced_covers Q i (Q.f x)
  have hx := (F.chart.source_iff x).mpr hF
  have eq : Q.q (i.inc (F.σ (Q.f x)),(F.chart.map x).2) = x := by
    rw [← F.inv _ hF, ← F.chart.over _ hx]
    exact F.chart.map.left_inv hx
  have h := directCurvature20 Q A AK hA (F.σ (Q.f x)) (F.chart.map x).2 b c
  rw [eq] at h
  exact h

/-- All local and global assertions refer to the *same* splitting of the
holomorphic tangent sequence, namely `associatedFamily Q A`. The metric
and the Kähler form are written in all the frames coming from the
reduction. Their transition identities and Lie derivatives are included
in the statement. No real-form condition is needed for these assertions. -/
structure AssociatedKahler
    (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (m : FiberMetric) (A : PrincipalConnection π) (AK : PrincipalConnection i.bundle) : Prop where
  induced : ∀ (p : P.carrier) (y : Y.carrier) (b : S.model),
    (associatedFamily Q A (Q.q (p,y))).val b =
      tangentD ℂ P.model X.model (fun t : P.carrier => Q.q (t,y)) p (A.horizontal p b)
  smooth : Canonical.SmoothLift (E := X.model) (B := S.model) Q.f
    (fun x b => (associatedFamily Q A x).val b)
  pure : ∀ (x : X.carrier) (b : S.model),
    ((1/2:ℝ) • (associatedFamily Q A x).val b,
      (1/2:ℝ) • (associatedFamily Q A x).val (I • b)) ∈ canonicalGraph X x
  sections : ∀ {O : Set S.carrier}, IsOpen O → ∀ {σ : S.carrier → R},
    ContMDiffOn IS IR ∞ σ O → (∀ s ∈ O, i.bundle.proj (σ s) = s) →
    ∃ a : ReducedFrame Q i, a.chart.base = O ∧ a.σ = σ
  cover : ∀ s : S.carrier, ∃ F : ReducedFrame Q i, s ∈ F.chart.base
  changes : ∀ F G : ReducedFrame Q i, CompatibleOn F.chart G.chart (LinearMap.range (tauK C Y))
  unitary : ∀ (F G : ReducedFrame Q i) {s : S.carrier}, s ∈ F.chart.base ∩ G.chart.base →
    let g := transition F.chart G.chart s
    MDifferentiable JY JY g ∧ ∀ (y : Y.carrier) (u v : Y.model),
      let d : Y.model →L[ℝ] Y.model := mfderiv IY IY g y
      m.tensor (g y) (d u) (d v) = m.tensor y u v
  frame : ∀ (F : ReducedFrame Q i) (x : X.carrier), x ∈ F.chart.map.source → ∀ b : S.model,
    mfderiv IX IP F.chart.map x ((associatedFamily Q A x).val b) =
      (b,F.velocity AK (Q.f x) b (F.chart.map x).2)
  graph : ∀ F : ReducedFrame Q i, F.chart.RepresentsGraph
    (fun s b => ⟨_,anti_mem F AK s (toConj b)⟩) (canonicalGraph X)
  block : ∀ (F : ReducedFrame Q i) (x : X.carrier), x ∈ F.chart.map.source → ∀ b : S.model,
    let L : S.model →ₗ[ℂ] X.model := (associatedFamily Q A x).val
    let d : X.model →L[ℝ] (S.model × Y.model) := mfderiv IX IP F.chart.map x
    let y := (F.chart.map x).2
    complexifiedValue (d ((1/2:ℝ) • L b)) (d (-((1/2:ℝ) • L (I • b)))) =
      ((b,F.plus AK (Q.f x) b y),toConj (0,dolbeaultPart (F.velocity AK (Q.f x)) (toConj b) y))
  relative : ∀ (F : ReducedFrame Q i) (s : S.carrier) (b : S.model),
    ContMDiff JY HTY ∞ (fun z => (⟨z,F.plus AK s b z⟩ : TangentBundle JY Y.carrier))
  symmetries : ∀ (F : ReducedFrame Q i) (s : S.carrier) (b : S.model),
    let a := F.velocity AK s b
    a ∈ LinearMap.range (tauK C Y) ∧ HolomorphicField a ∧ KillingField m a ∧
      Canonical.PreservesOmega m a
  preserves : ∀ (F : ReducedFrame Q i) (v : S.model → TangentBundle IS S.carrier)
    (e : FiberCoordinate Y.model Y.carrier) (p : S.model × Y.model),
    ContMDiffAt IS TS ∞ v p.1 → p.2 ∈ e.map.target → (v p.1).proj ∈ F.chart.base →
    ∀ b : S.model → S.model, DifferentiableAt ℝ b p.1 →
    ∀ L N : S.model × Y.model → Y.model, DifferentiableAt ℝ L p → DifferentiableAt ℝ N p →
    let Z := fun q : S.model × Y.model => (b q.1,F.chartField AK v e q)
    UnitaryProduct.lieDerivativeOnVerticalFields
      (Canonical.fiberTensor m e (ContinuousLinearMap.id ℝ Y.model)) Z L N p = 0 ∧
    UnitaryProduct.lieDerivativeOnVerticalFields
      (Canonical.fiberTensor m e ((I • ContinuousLinearMap.id ℂ Y.model).restrictScalars ℝ))
      Z L N p = 0
  complete : ∀ γ : ℝ → S.carrier,
    (∀ t ∈ unitInterval, ContMDiffAt 𝓘(ℝ,ℝ) IS ∞ γ t) →
    ∀ x₀ : X.carrier, Q.f x₀ = γ 0 →
      ProperHorizontalLift.LiftTo (I := IX) Q.f γ
        (fun t x => (associatedReal Q A x).comp (mfderiv 𝓘(ℝ,ℝ) IS γ t)) 0 1 x₀
  curvature20 : ∀ (x : X.carrier) (b c : S.model),
    component20 (S := S) (Y := X) (directBracket Q A x) b c = 0

omit [T2Space J] [SecondCountableTopology J] [IsManifold 𝓘(ℝ,K) ∞ J]
    [FiniteDimensional ℝ D] [T2Space R] [SecondCountableTopology R] in
/-- Li–Sheng, Lemma 4.23. The inputs are the holomorphic principal
bundle and its quotient, a compact reduction, and the principal Chern
connection in the sense of the preceding paragraph of the paper. The
existence theorem for that principal connection is not part of this
lemma. The atlas object of Proposition 4.12 uses the surjective smooth
bundle convention of Definition 4.1. The formula and all
the geometric identities are valid even for the empty fibre. -/
theorem associatedChernConnection
    (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (m : FiberMetric) (hm : IsometricAction C m)
    (A : PrincipalConnection π) (AK : PrincipalConnection i.bundle) (hA : IsUnitary i A AK) :
    AssociatedKahler Q m A AK ∧
    (Function.Injective (tauG H Y) → Direct C Y) ∧
    (∀ direct : Direct C Y, ∀ (F : ReducedFrame Q i) (x : X.carrier),
      x ∈ F.chart.map.source → ∀ b : S.model,
      F.chart.localChern direct (fun s v => ⟨_,anti_mem F AK s (toConj v)⟩) x b =
        (associatedFamily Q A x).val b) ∧
    (Function.Surjective Q.f ↔ Nonempty Y.carrier ∨ IsEmpty S.carrier) ∧
    (∀ direct : Direct C Y, ∀ onto : Function.Surjective Q.f,
      FiniteDimensional ℝ (symmetries Q m hm direct).space ∧
      ∀ {ι : Type*} (W : UnitaryAtlas (unitaryCharts Q i m hm onto) ι),
        ∃ hw : KCompatible (symmetries Q m hm direct) W,
          Nonempty (Canonical.Presented (symmetries Q m hm direct) (canonicalGraph X) ⟨W,hw⟩) ∧
          ∀ (D' : Canonical.Presented (symmetries Q m hm direct) (canonicalGraph X) ⟨W,hw⟩),
            D'.SplitSmooth ∧ ∀ H', Canonical.IsChern D' H' ↔
              H' = fun x b => (associatedFamily Q A x).val b) := by
  refine ⟨?_,direct_of_injective Q C,?_,projection_onto_iff Q i,?_⟩
  · exact {
      induced := associated_on Q A
      smooth := associated_tangent_smooth Q m hm A AK hA
      pure := associated_pure Q A
      sections := fun ho _ hs he => exists_reducedFrame Q i ho hs he
      cover := reduced_covers Q i
      changes := reduced_compatible
      unitary := fun F G _ hs => ⟨reduced_hol F G hs,reduced_isometry hm F G hs⟩
      frame := fun F => F.associated_coordinates A AK hA
      graph := fun F => F.representsCanonical A AK hA
      block := fun F => F.inducedBlock A AK hA
      relative := fun F => F.relative m hm AK
      symmetries := fun F s b => by
        have hv := F.velocity_mem AK s b
        obtain ⟨hu,hk⟩ := tauK_fields Q C m hm ⟨_,hv⟩
        exact ⟨hv,hu,hk,F.preservesOmega AK m hm s b⟩
      preserves := fun F => F.preservesOnVerticalFields AK m hm (F.velocity_smooth m hm AK)
      complete := associatedComplete Q A
      curvature20 := all_curvature20 Q A AK hA }
  · intro direct F x hx b
    have he := real_from_anti F AK direct (Q.f x) b
    dsimp only at he
    unfold FullUnitaryFrame.localChern
    rw [he]
    have h := F.chart.deriv_inverse_left hx ((associatedFamily Q A x).val b)
    rw [F.associated_coordinates A AK hA _ hx] at h
    exact h
  · intro direct onto
    refine ⟨?_,fun W => comparison Q i m hm direct onto A AK hA W⟩
    change FiniteDimensional ℝ (LinearMap.range (tauK C Y))
    infer_instance

end ComplexFiberBundle.Geometry.ChernConnections.Assoc423
end
