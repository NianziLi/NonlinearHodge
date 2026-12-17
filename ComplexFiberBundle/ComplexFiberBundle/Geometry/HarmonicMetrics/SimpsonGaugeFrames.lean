import ComplexFiberBundle.Geometry.HarmonicMetrics.SimpsonInducedEndpoints
import ComplexFiberBundle.Geometry.PrincipalBundles.PrincipalGaugeExtension

/-! # Induced Higgs operators in extended principal gauges -/

noncomputable section

set_option quotPrecheck false

open Complex Filter Set CategoryTheory
open scoped Manifold Topology

namespace NonlinearHodge.PaperGeometry.AdmissiblePresentations

open AssociatedHiggs HiggsMorphisms SimpsonReduction

universe u

local notation "J(" X ")" => 𝓘(ℂ,ComplexManifold.model X)
local notation "I(" X ")" => 𝓘(ℝ,ComplexManifold.model X)
local instance gaugeFrameRealModel (M : ComplexManifold.{u}) : NormedSpace ℝ M.model :=
  NormedSpace.restrictScalars ℝ ℂ M.model
local instance gaugeFrameTowerModel (M : ComplexManifold.{u}) : IsScalarTower ℝ ℂ M.model :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

variable {Γ : Type u} [Group Γ] (R : Groups Γ)
variable {T L : ComplexManifold.{u}} [Group L.carrier]

/-- The real form and identity-centered gauge derivative used in the
principal Simpson coefficients at one point of a common reduction. -/
structure CommonGaugeAt (T L : ComplexManifold.{u}) [Group L.carrier] where
  point : T.carrier
  gauge : T.carrier → L.carrier
  compact : Submodule ℝ L.model
  compactSubgroup : CompactSubgroupAt L compact
  direct : ∀ a : compact, Complex.I • a.val ∈ compact → a = 0
  spans : Function.Surjective (ChernConnection.sumMap compact)
  differentiable : MDifferentiableAt I(T) I(L) (fun t => (gauge point)⁻¹ * gauge t) point

variable (A : Object R) (C : CommonGaugeAt T L)

/-- Endpoint Lie group data for extending a common principal gauge.
The change of compact frame is expressed in the endpoint group used
by the action on the fiber. -/
structure GaugeExtensionAt (q : L.carrier →* R.G A.i) (a : R.G A.i) (y : A.fiber.carrier) where
  groupManifold : ComplexManifold.{u}
  [group : Group groupManifold.carrier]
  identify : groupManifold.carrier ≃* R.G A.i
  p : L.carrier →* groupManifold.carrier
  adjusts : ∀ h, identify (p h) = q h
  compact : Submodule ℝ groupManifold.model
  compactSubgroup : CompactSubgroupAt groupManifold compact
  direct : ∀ k : compact, Complex.I • k.val ∈ compact → k = 0
  spans : Function.Surjective (ChernConnection.sumMap compact)
  hom_hol : MDifferentiableAt J(L) J(groupManifold)
    (inCompactFrame p (identify.symm a)) 1
  orbit_hol : MDifferentiableAt J(groupManifold) J(A.fiber)
    (fun k => identify k • y) 1
  compact_inclusion : Set.MapsTo (inCompactFrame p (identify.symm a))
    C.compactSubgroup.subgroup compactSubgroup.subgroup

attribute [instance] GaugeExtensionAt.group

variable {R A C} {q : L.carrier →* R.G A.i} {a : R.G A.i} {y : A.fiber.carrier}
  (P : GaugeExtensionAt R A C q a y)

/-- The compact-frame homomorphism preserves the compact Lie algebras
because the conjugated homomorphism preserves the compact subgroups. -/
theorem GaugeExtensionAt.compact_preserved (z : L.model) (hz : z ∈ C.compact) :
    mfderiv J(L) J(P.groupManifold) (inCompactFrame P.p (P.identify.symm a)) 1 z ∈ P.compact :=
  C.compactSubgroup.derivative_mem P.compactSubgroup P.hom_hol
    (by simp [inCompactFrame]) P.compact_inclusion z hz

/-- The common coefficient on the base, before applying either fiber
action. Its two components are the Higgs and Dolbeault coefficients. -/
def CommonGaugeAt.coefficients (C : CommonGaugeAt T L) (v : T.model) : L.model × L.model :=
  let A := flatGaugeCoefficient C.gauge C.point
  (plus (selfAdjointPart C.compact C.direct C.spans A) v,
    minus (unitaryPart C.compact C.direct C.spans A) v)

include P in
theorem GaugeExtensionAt.common_orbit_hol :
    MDifferentiableAt J(L) J(A.fiber) (compactFrameOrbit R A q a y) 1 := by
  have he : inCompactFrame P.p (P.identify.symm a) 1 = 1 := by simp [inCompactFrame]
  have h := P.orbit_hol.comp_of_eq 1 P.hom_hol he
  have eq : (fun k => P.identify k • y) ∘ inCompactFrame P.p (P.identify.symm a) =
      compactFrameOrbit R A q a y := by
    funext k
    change P.identify (P.identify.symm a * P.p k * (P.identify.symm a)⁻¹) • y =
      (a * q k * a⁻¹) • y
    simp [P.adjusts]
  rwa [eq] at h

/-- The geometric endpoint coefficient, computed using the extended
gauge and the derivative of its own fiber action. -/
def GaugeExtensionAt.coefficients (v : T.model) : A.fiber.model × A.fiber.model :=
  let A' := flatGaugeCoefficient (extendedGauge P.p (P.identify.symm a) C.gauge) C.point
  let O : P.groupManifold.model →L[ℂ] A.fiber.model :=
    mfderiv J(P.groupManifold) J(A.fiber) (fun h => P.identify h • y) 1
  (O (plus (selfAdjointPart P.compact P.direct P.spans A') v),
    O (minus (unitaryPart P.compact P.direct P.spans A') v))

/-- The endpoint coefficient factors through the orbit of the common
principal group. This also covers non-injective structure-group maps. -/
theorem GaugeExtensionAt.coefficients_eq (v : T.model) :
    P.coefficients v =
      let O : L.model →L[ℂ] A.fiber.model := mfderiv J(L) J(A.fiber) (compactFrameOrbit R A q a y) 1
      let c := C.coefficients v
      (O c.1,O c.2) := by
  letI : MulAction P.groupManifold.carrier A.fiber.carrier :=
    MulAction.compHom A.fiber.carrier P.identify.toMonoidHom
  have h := associated_simpson_pair_extended_gauge y P.orbit_hol P.p (P.identify.symm a)
    C.gauge C.point C.differentiable P.hom_hol C.compact P.compact C.direct C.spans P.direct P.spans
    P.compact_preserved v
  have eq : (fun h : L.carrier => inCompactFrame P.p (P.identify.symm a) h • y) =
      compactFrameOrbit R A q a y := by
    funext k
    change P.identify (P.identify.symm a * P.p k * (P.identify.symm a)⁻¹) • y =
      (a * q k * a⁻¹) • y
    simp [P.adjusts]
  rw [eq] at h
  exact h


@[simp] theorem GaugeExtensionAt.coefficients_zero : P.coefficients 0 = (0,0) := by
  simp [coefficients,plus,minus]
  exact map_zero _

section Cover

variable {E : Type u} [MulAction Γ E] [TopologicalSpace E] [ContinuousConstSMul Γ E]
variable {S : ComplexManifold.{u}} {p : E → S.carrier} (cover : IsCoveringMap p)
  (inv : ∀ (g : Γ) (e : E), p (g • e) = p e)
  (free : ∀ (e : E) (g h : Γ), g • e = h • e → g = h)
  (onto : Function.Surjective p) (transitive : ∀ a b : E, p a = p b → ∃ g : Γ, g • a = b)
  [∀ A : Object R, Nonempty A.fiber.carrier]
variable (obj : Object R → HiggsMorphisms.Object S)
  (identify : ∀ A : Object R, Suspended R E A ≃ₜ (obj A).total.carrier)
  (over : ∀ (A : Object R) (e : E) (y : A.fiber.carrier),
    (obj A).projection (identify A (Quotient.mk _ (e,y))) = p e)
  (K : Subgroup Γ) [K.FiniteIndex]

local instance gaugeFrameDeckAction (A : Object R) : MulAction Γ A.fiber.carrier := deckAction R A

local notation "Cov" => (Suspension.subgroupBaseManifold cover inv free K onto transitive)
local notation "Ind(" A ")" => InducedEndpoint R cover inv free onto transitive obj identify over K A

/-- Regard the base-coordinate space as a complex manifold to take
derivatives of the local principal gauge. -/
private abbrev baseCoordinateManifold (B : ComplexManifold.{u}) : ComplexManifold.{u} where
  carrier := B.model
  model := B.model
  charted := inferInstance
  smoothAtlas := inferInstance
  hausdorff := inferInstance
  countableBasis := inferInstance

local notation "Coord" => (baseCoordinateManifold Cov)

variable {A B : Object R} (f : A ⟶ B)
  (P : InducedEndpoint R cover inv free onto transitive obj identify over K A)
  (Q : InducedEndpoint R cover inv free onto transitive obj identify over K B)

/-- The actual associated gauge chart in the induced realization. -/
def inducedGaugeChart (left : Ind(A)) (q : L.carrier →* R.G A.i) (a : R.G A.i)
    (lift : (Cov).model → E) (gauge : (Cov).model → L.carrier) (y : A.fiber.carrier) :
    (Cov).model × A.fiber.model → left.induced.total.carrier :=
  left.points ∘ compactReductionChart R cover inv free onto transitive obj identify over K A q a lift gauge y

theorem inducedGaugeChart_square
    (p₁ : L.carrier →* R.G A.i) (p₂ : L.carrier →* R.G B.i)
    (equiv : ∀ h y, f.map (p₁ h • y) = p₂ h • f.map y)
    (a : R.G A.i) (b : R.G B.i) (lift : (Cov).model → E)
    (gauge : (Cov).model → L.carrier) (y : A.fiber.carrier) (s : (Cov).model) :
    let ψ := compactFrameFiberMap R f a b
    inducedSuspensionMap f P Q ∘
      inducedGaugeChart cover inv free onto transitive obj identify over K P p₁ a lift gauge y
        =ᶠ[𝓝 (s,0)]
      fun z => inducedGaugeChart cover inv free onto transitive obj identify over K Q p₂ b
        lift gauge (ψ y) (z.1,inFiberCoordinates ψ y z.2) := by
  filter_upwards [compactReductionChart_square R cover inv free onto transitive obj identify over K f
    p₁ p₂ equiv a b lift gauge y s] with z hz
  rw [Function.comp_apply,inducedGaugeChart,Function.comp_apply,inducedSuspensionMap,
    P.points.symm_apply_apply,inducedGaugeChart,Function.comp_apply,← hz]

/-- Local realization of the two endpoint operators in the gauges
induced by the common harmonic reduction. The graph and Higgs
representations use the operators computed from each endpoint gauge. -/
structure InducedGaugeCoordinatesAt (p₁ : L.carrier →* R.G A.i) (p₂ : L.carrier →* R.G B.i)
    (x : P.induced.total.carrier) where
  common : CommonGaugeAt Coord L
  a : R.G A.i
  b : R.G B.i
  lift : (Cov).model → E
  fiberPoint : A.fiber.carrier
  source : GaugeExtensionAt R A common p₁ a fiberPoint
  target : GaugeExtensionAt R B common p₂ b (compactFrameFiberMap R f a b fiberPoint)
  coordinates : P.induced.total.model → (Cov).model × A.fiber.model
  centered : coordinates (extChartAt J(P.induced.total) x x) = (common.point,0)
  inverse : inducedGaugeChart cover inv free onto transitive obj identify over K
      P p₁ a lift common.gauge fiberPoint ∘ coordinates =ᶠ[𝓝 (extChartAt J(P.induced.total) x x)]
    (extChartAt J(P.induced.total) x).symm
  sourceDerivative : ((Cov).model × A.fiber.model) ≃L[ℝ] P.induced.total.model
  targetDerivative : ((Cov).model × B.fiber.model) →L[ℝ] Q.induced.total.model
  source_differentiates : HasFDerivAt coordinates sourceDerivative.symm.toContinuousLinearMap
    (extChartAt J(P.induced.total) x x)
  target_differentiates : HasFDerivAt
    (extChartAt J(Q.induced.total) (inducedSuspensionMap f P Q x) ∘
      inducedGaugeChart cover inv free onto transitive obj identify over K
        Q p₂ b lift common.gauge (compactFrameFiberMap R f a b fiberPoint))
      targetDerivative (common.point,0)
  source_graph (r t) : InDolbeaultGraph (fun v => (source.coefficients v).2) r t →
    sourceDerivative r + Complex.I • sourceDerivative t = 0
  target_graph (r t) : InDolbeaultGraph (fun v => (target.coefficients v).2) r t →
    targetDerivative r + Complex.I • targetDerivative t = 0
  source_higgs (v : (Cov).model) :
    P.induced.theta x v = sourceDerivative (0,(source.coefficients v).1)
  target_higgs (v : (Cov).model) :
    Q.induced.theta (inducedSuspensionMap f P Q x) v = targetDerivative (0,(target.coefficients v).1)


/-- A pair of local gauges for equivariant fiber maps. The coordinate and
operator data depend only on the projections and on the chosen fiber map. -/
structure InducedGaugeFramesAt (x : P.induced.total.carrier) where
  p₁ : L.carrier →* R.G A.i
  p₂ : L.carrier →* R.G B.i
  equivariant (h y) : f.map (p₁ h • y) = p₂ h • f.map y
  localData : InducedGaugeCoordinatesAt cover inv free onto transitive obj identify over K f P Q p₁ p₂ x

variable {cover inv free onto transitive obj identify over K f P Q}

variable {x : P.induced.total.carrier}
  (F : InducedGaugeFramesAt cover inv free onto transitive obj identify over K f P Q (L := L) x)

private theorem InducedGaugeFramesAt.represents :
    let ψ := compactFrameFiberMap R f F.localData.a F.localData.b
    writtenInExtChartAt J(P.induced.total) J(Q.induced.total) x (inducedSuspensionMap f P Q)
      =ᶠ[𝓝 (extChartAt J(P.induced.total) x x)]
      extChartAt J(Q.induced.total) (inducedSuspensionMap f P Q x) ∘
        inducedGaugeChart cover inv free onto transitive obj identify over K Q F.p₂ F.localData.b
          F.localData.lift F.localData.common.gauge (ψ F.localData.fiberPoint) ∘
        (fun q => (q.1,inFiberCoordinates ψ F.localData.fiberPoint q.2)) ∘ F.localData.coordinates := by
  let ψ := compactFrameFiberMap R f F.localData.a F.localData.b
  have hc : Tendsto F.localData.coordinates (𝓝 (extChartAt J(P.induced.total) x x)) (𝓝 (F.localData.common.point,0)) :=
    F.localData.centered ▸ F.localData.source_differentiates.continuousAt
  have hchart := (inducedGaugeChart_square cover inv free onto transitive obj identify over K f P Q
    F.p₁ F.p₂ F.equivariant F.localData.a F.localData.b F.localData.lift F.localData.common.gauge F.localData.fiberPoint F.localData.common.point).comp_tendsto hc
  filter_upwards [hchart,F.localData.inverse] with z hz h
  change extChartAt J(Q.induced.total) (inducedSuspensionMap f P Q x)
    (inducedSuspensionMap f P Q ((extChartAt J(P.induced.total) x).symm z)) = _
  rw [← h]
  exact congrArg (extChartAt J(Q.induced.total) (inducedSuspensionMap f P Q x)) hz

/-- Build the comparison from the two operators computed in the
extended gauges. The common coefficients are obtained by differentiation
of the actual structure-group maps. -/
def InducedGaugeFramesAt.toPrincipalMap :
    SmoothPrincipalMapAt (H := L) (inducedSuspensionMap f P Q) x
      (compactFrameFiberMap R f F.localData.a F.localData.b) := by
  have src := graph_derivative_identities F.localData.sourceDerivative.toContinuousLinearMap
    (fun v => (F.localData.source.coefficients v).2) (by simp) F.localData.source_graph
  have tgt := graph_derivative_identities F.localData.targetDerivative
    (fun v => (F.localData.target.coefficients v).2) (by simp) F.localData.target_graph
  refine
    { fiberPoint := F.localData.fiberPoint
      chart :=
        { sourceChart := F.localData.coordinates
          targetChart := extChartAt J(Q.induced.total) (inducedSuspensionMap f P Q x) ∘
            inducedGaugeChart cover inv free onto transitive obj identify over K
              Q F.p₂ F.localData.b F.localData.lift F.localData.common.gauge (compactFrameFiberMap R f F.localData.a F.localData.b F.localData.fiberPoint)
          fiber := inFiberCoordinates (compactFrameFiberMap R f F.localData.a F.localData.b) F.localData.fiberPoint
          sourceDerivative := F.localData.sourceDerivative
          targetDerivative := F.localData.targetDerivative
          fiberDerivative := mfderiv J(A.fiber) J(B.fiber) (compactFrameFiberMap R f F.localData.a F.localData.b) F.localData.fiberPoint
          source_differentiates := F.localData.source_differentiates
          target_differentiates := by
            rw [F.localData.centered]
            simpa [inFiberCoordinates,decode_zero,encode_center] using F.localData.target_differentiates
          fiber_differentiates := by
            rw [F.localData.centered]
            exact inFiberCoordinates_hasFDerivAt _ _
          represents := F.represents
          continuous := ?_
          sourceCoeff := fun v => (F.localData.source.coefficients v).2
          targetCoeff := fun v => (F.localData.target.coefficients v).2
          source_vertical := src.1
          target_vertical := tgt.1
          source_graph := src.2
          target_graph := tgt.2 }
      centered := congrArg Prod.snd F.localData.centered
      fiber_chart := rfl
      origin := 1
      orbit₁ := compactFrameOrbit R A F.p₁ F.localData.a F.localData.fiberPoint
      orbit₂ := compactFrameOrbit R B F.p₂ F.localData.b (compactFrameFiberMap R f F.localData.a F.localData.b F.localData.fiberPoint)
      orbit_center := compactFrameOrbit_one R A F.p₁ F.localData.a F.localData.fiberPoint
      equivariant := compactFrameOrbit_equivariant R f F.p₁ F.p₂ F.equivariant F.localData.a F.localData.b F.localData.fiberPoint
      orbit_hol := F.localData.source.common_orbit_hol
      principalDbar := fun v => (F.localData.common.coefficients v).2
      principalHiggs := fun v => (F.localData.common.coefficients v).1
      sourceDbar := fun v => congrArg Prod.snd (F.localData.source.coefficients_eq v)
      targetDbar := fun v => congrArg Prod.snd (F.localData.target.coefficients_eq v)
      sourceTheta := fun v => (F.localData.source_higgs v).trans
        (congrArg (fun z : A.fiber.model => F.localData.sourceDerivative (0,z))
          (congrArg Prod.fst (F.localData.source.coefficients_eq v)))
      targetTheta := fun v => (F.localData.target_higgs v).trans
        (congrArg (fun z : B.fiber.model => F.localData.targetDerivative (0,z))
          (congrArg Prod.fst (F.localData.target.coefficients_eq v))) }
  have h := Suspension.continuous_mapFiber (E := E) f.map
    (fun h : K => equivariant_monodromy R f.admissible h.val) f.map.holomorphic.continuous
  exact (Q.points.continuous.comp (h.comp P.points.symm.continuous)).continuousAt

/-- The comparison used by the faithful functor, with the local
operator representations provided in induced endpoint gauges and the
independence identifications performed on the same cover. -/
theorem commonHarmonicComparison_of_inducedGaugeFrames
    (frames : ∀ x, ∃ (L : ComplexManifold.{u}) (group : Group L.carrier),
      letI := group
      Nonempty (InducedGaugeFramesAt cover inv free onto transitive obj identify over K f P Q
        (L := L) x)) :
    CommonHarmonicComparison R cover inv free onto transitive obj identify over f := by
  apply commonHarmonicComparison_of_inducedFrames f P Q
  intro x
  obtain ⟨L,group,⟨F⟩⟩ := frames x
  letI := group
  exact ⟨L,compactFrameFiberMap R f F.localData.a F.localData.b,⟨F.toPrincipalMap⟩⟩


variable (frames : ∀ {A B : Object R} (f : A ⟶ B),
  ∃ (K : Subgroup Γ) (fin : K.FiniteIndex), letI := fin
    ∃ (P : InducedEndpoint R cover inv free onto transitive obj identify over K A)
      (Q : InducedEndpoint R cover inv free onto transitive obj identify over K B),
      ∀ x, ∃ (L : ComplexManifold.{u}) (group : Group L.carrier), letI := group
        Nonempty (InducedGaugeFramesAt cover inv free onto transitive obj identify over K f P Q
          (L := L) x))

include frames in
private theorem comparisonFromInducedGaugeFrames {A B : Object R} (f : A ⟶ B) :
    CommonHarmonicComparison R cover inv free onto transitive obj identify over f := by
  obtain ⟨K,fin,P,Q,h⟩ := frames f
  letI := fin
  exact commonHarmonicComparison_of_inducedGaugeFrames (f := f) (P := P) (Q := Q) h

/-- The nonlinear Simpson functor with its arrow comparison obtained
from the extended smooth gauges and the independence isomorphisms. -/
abbrev simpsonFromInducedGaugeFrames : Object R ⥤ HiggsMorphisms.Object S :=
  simpsonFromFiniteCovers R cover inv free onto transitive obj identify over
    (fun f => comparisonFromInducedGaugeFrames frames f)

theorem simpsonFromInducedGaugeFrames_faithful (e : E) :
    (simpsonFromInducedGaugeFrames (R := R) (cover := cover) (inv := inv)
      (free := free) (onto := onto) (transitive := transitive) (obj := obj)
      (identify := identify) (over := over) @frames).Faithful :=
  simpsonFromFiniteCovers_faithful R cover inv free onto transitive obj identify over
    (fun f => comparisonFromInducedGaugeFrames frames f) e

end Cover


end NonlinearHodge.PaperGeometry.AdmissiblePresentations

