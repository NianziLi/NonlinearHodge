import ComplexFiberBundle.Geometry.HarmonicMetrics.SimpsonFromFiniteCovers
import ComplexFiberBundle.Geometry.HiggsBundles.SmoothPrincipalHiggsMap

/-! # The common reduction comparison in smooth frames on a finite cover -/

noncomputable section
set_option quotPrecheck false

open CategoryTheory Filter Set Topology
open scoped Manifold Topology

namespace NonlinearHodge.PaperGeometry.AdmissiblePresentations

open AssociatedHiggs HiggsMorphisms

universe u

variable {Γ E : Type u} [Group Γ] [MulAction Γ E] [TopologicalSpace E]
  [ContinuousConstSMul Γ E] (R : Groups Γ)
variable {S : ComplexManifold.{u}} {p : E → S.carrier} (cover : IsCoveringMap p)
  (inv : ∀ (g : Γ) (e : E), p (g • e) = p e)
  (free : ∀ (e : E) (g h : Γ), g • e = h • e → g = h)
  (onto : Function.Surjective p) (transitive : ∀ a b : E, p a = p b → ∃ g : Γ, g • a = b)
  [∀ A : Object R, Nonempty A.fiber.carrier]
variable (obj : Object R → HiggsMorphisms.Object S)
  (identify : ∀ A : Object R, Suspended R E A ≃ₜ (obj A).total.carrier)
  (over : ∀ (A : Object R) (e : E) (y : A.fiber.carrier),
    (obj A).projection (identify A (Quotient.mk _ (e,y))) = p e)

local notation "J(" X ")" => 𝓘(ℂ, ComplexManifold.model X)
local instance smoothReductionRealModel (M : ComplexManifold.{u}) : NormedSpace ℝ M.model :=
  NormedSpace.restrictScalars ℝ ℂ M.model
local instance smoothReductionTowerModel (M : ComplexManifold.{u}) : IsScalarTower ℝ ℂ M.model :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl
local instance smoothReductionDeckAction (A : Object R) : MulAction Γ A.fiber.carrier := deckAction R A

variable (K : Subgroup Γ) [K.FiniteIndex]
local notation "D(" A ")" => onIntermediateCover R cover inv free onto transitive obj identify over K A
local notation "Cbase" =>
  (Suspension.subgroupBaseManifold cover inv free K onto transitive)

variable {A B : Object R} (f : A ⟶ B)
local notation "mapK" => (show (D(A)).total.carrier → (D(B)).total.carrier from
  Suspension.mapFiber (Γ := K) (E := E) f.map (fun h => equivariant_monodromy R f.admissible h.val))

/-- Relabel the fiber map by the constant changes of the endpoint compact
frames. -/
def compactFrameFiberMap (a : R.G A.i) (b : R.G B.i) :
    ComplexManifold.HolomorphicMap A.fiber B.fiber where
  toFun y := b • f.map (a⁻¹ • y)
  holomorphic := (B.holomorphicAction b).comp (f.map.holomorphic.comp (A.holomorphicAction a⁻¹))

variable {L : ComplexManifold.{u}} [Group L.carrier]

/-- The orbit in the endpoint frame after moving the image of the common
compact subgroup into the chosen endpoint compact form. -/
def compactFrameOrbit (A : Object R) (q : L.carrier →* R.G A.i)
    (c : R.G A.i) (y : A.fiber.carrier) (h : L.carrier) : A.fiber.carrier :=
  (c * q h * c⁻¹) • y

omit [∀ A : Object R, Nonempty A.fiber.carrier] in
@[simp] theorem compactFrameOrbit_one (A : Object R) (q : L.carrier →* R.G A.i)
    (c : R.G A.i) (y : A.fiber.carrier) :
    compactFrameOrbit R A q c y 1 = y := by
  simp [compactFrameOrbit]

omit [∀ A : Object R, Nonempty A.fiber.carrier] in
theorem compactFrameOrbit_equivariant
    (p₁ : L.carrier →* R.G A.i) (p₂ : L.carrier →* R.G B.i)
    (equiv : ∀ h y, f.map (p₁ h • y) = p₂ h • f.map y)
    (a : R.G A.i) (b : R.G B.i) (y : A.fiber.carrier) :
    compactFrameFiberMap R f a b ∘ compactFrameOrbit R A p₁ a y =
      compactFrameOrbit R B p₂ b (compactFrameFiberMap R f a b y) := by
  funext h
  change b • f.map (a⁻¹ • ((a * p₁ h * a⁻¹) • y)) =
    (b * p₂ h * b⁻¹) • (b • f.map (a⁻¹ • y))
  simp only [← mul_smul, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
  rw [mul_smul, equiv, mul_smul]

/-- Use the same local lift of the base and common gauge in both endpoint
suspensions, with their two constant compact frame adjustments. -/
def compactReductionChart (A : Object R) (q : L.carrier →* R.G A.i)
    (c : R.G A.i) (lift : (Cbase).model → E) (gauge : (Cbase).model → L.carrier)
    (y : A.fiber.carrier) (z : (Cbase).model × A.fiber.model) : (D(A)).total.carrier :=
  (Quotient.mk _ (lift z.1,(q (gauge z.1) * c⁻¹) • decode A.fiber y z.2) :
    Suspension.Total K E A.fiber.carrier)

theorem compactReductionChart_square
    (p₁ : L.carrier →* R.G A.i) (p₂ : L.carrier →* R.G B.i)
    (equiv : ∀ h y, f.map (p₁ h • y) = p₂ h • f.map y)
    (a : R.G A.i) (b : R.G B.i) (lift : (Cbase).model → E) (gauge : (Cbase).model → L.carrier)
    (y : A.fiber.carrier) (s : (Cbase).model) :
    let ψ := compactFrameFiberMap R f a b
    (fun z => mapK (compactReductionChart R cover inv free onto transitive obj identify over K
      A p₁ a lift gauge y z)) =ᶠ[𝓝 (s,0)]
      fun z => compactReductionChart R cover inv free onto transitive obj identify over K
        B p₂ b lift gauge (ψ y) (z.1,inFiberCoordinates ψ y z.2) := by
  let ψ := compactFrameFiberMap R f a b
  have hdec := (decode_hol A.fiber (zero_mem_centeredTarget A.fiber y)).continuousAt
  have hcenter : ψ (decode A.fiber y 0) = ψ y := by rw [decode_zero]
  have hcont : ContinuousAt (fun z : A.fiber.model => ψ (decode A.fiber y z)) 0 :=
    ψ.holomorphic.continuous.continuousAt.comp hdec
  have hy := (chartAt B.fiber.model (ψ y)).open_source.mem_nhds
    (mem_chart_source B.fiber.model (ψ y))
  rw [← hcenter] at hy
  filter_upwards [continuous_snd.continuousAt.eventually_mem (hcont.eventually_mem hy)] with z hz
  rw [hcenter] at hz
  have e := decode_encode B.fiber (x := ψ y) hz
  change (Quotient.mk _ (lift z.1, f.map ((p₁ (gauge z.1) * a⁻¹) • decode A.fiber y z.2)) :
      Suspension.Total K E B.fiber.carrier) =
    Quotient.mk _ (lift z.1,(p₂ (gauge z.1) * b⁻¹) • decode B.fiber (ψ y)
      (encode B.fiber (ψ y) (ψ (decode A.fiber y z.2))))
  rw [e,mul_smul,equiv]
  congr 2
  change p₂ (gauge z.1) • f.map (a⁻¹ • decode A.fiber y z.2) =
    (p₂ (gauge z.1) * b⁻¹) • (b • f.map (a⁻¹ • decode A.fiber y z.2))
  rw [← mul_smul, mul_assoc, inv_mul_cancel, mul_one]


/-- Common smooth frames representing the induced principal operators
on the pullbacks of the two chosen endpoint Higgs bundles. The orbit
derivatives are taken in the compact frames related by constant
conjugation. -/
structure SmoothReductionChartsAt (x : (D(A)).total.carrier) where
  groupManifold : ComplexManifold.{u}
  [group : Group groupManifold.carrier]
  p₁ : groupManifold.carrier →* R.G A.i
  p₂ : groupManifold.carrier →* R.G B.i
  equivariant (h y) : f.map (p₁ h • y) = p₂ h • f.map y
  a : R.G A.i
  b : R.G B.i
  lift : (Cbase).model → E
  gauge : (Cbase).model → groupManifold.carrier
  point : (Cbase).model
  fiberPoint : A.fiber.carrier
  coordinates : (D(A)).total.model → (Cbase).model × A.fiber.model
  centered : coordinates (extChartAt J((D(A)).total) x x) = (point,0)
  inverse : compactReductionChart R cover inv free onto transitive obj identify over K
      A p₁ a lift gauge fiberPoint ∘ coordinates =ᶠ[𝓝 (extChartAt J((D(A)).total) x x)]
    (extChartAt J((D(A)).total) x).symm
  sourceDerivative : ((Cbase).model × A.fiber.model) ≃L[ℝ] (D(A)).total.model
  targetDerivative : ((Cbase).model × B.fiber.model) →L[ℝ] (D(B)).total.model
  source_differentiates : HasFDerivAt coordinates sourceDerivative.symm.toContinuousLinearMap
    (extChartAt J((D(A)).total) x x)
  target_differentiates : HasFDerivAt
    ((extChartAt J((D(B)).total) (mapK x)) ∘
      (compactReductionChart R cover inv free onto transitive obj identify over K B p₂ b lift gauge
        (compactFrameFiberMap R f a b fiberPoint))) targetDerivative (point,0)
  orbit_hol : MDifferentiableAt J(groupManifold) J(A.fiber) (compactFrameOrbit R A p₁ a fiberPoint) 1
  principalDbar : (Cbase).model → groupManifold.model
  principalHiggs : (Cbase).model → groupManifold.model
  source_vertical (v : A.fiber.model) :
    sourceDerivative (0,Complex.I • v) = Complex.I • sourceDerivative (0,v)
  target_vertical (v : B.fiber.model) :
    targetDerivative (0,Complex.I • v) = Complex.I • targetDerivative (0,v)
  source_graph (v : (Cbase).model) :
    sourceDerivative (v,0) + Complex.I • sourceDerivative (Complex.I • v,0) +
      (2 : ℝ) • sourceDerivative
        (0,mfderiv J(groupManifold) J(A.fiber) (compactFrameOrbit R A p₁ a fiberPoint) 1 (principalDbar v)) = 0
  target_graph (v : (Cbase).model) :
    targetDerivative (v,0) + Complex.I • targetDerivative (Complex.I • v,0) +
      (2 : ℝ) • targetDerivative
        (0,mfderiv J(groupManifold) J(B.fiber)
          (compactFrameOrbit R B p₂ b (compactFrameFiberMap R f a b fiberPoint)) 1 (principalDbar v)) = 0
  source_theta (v : (Cbase).model) :
    (D(A)).theta x v = sourceDerivative
      (0,mfderiv J(groupManifold) J(A.fiber) (compactFrameOrbit R A p₁ a fiberPoint) 1 (principalHiggs v))
  target_theta (v : (Cbase).model) :
    (D(B)).theta (mapK x) v = targetDerivative
      (0,mfderiv J(groupManifold) J(B.fiber)
        (compactFrameOrbit R B p₂ b (compactFrameFiberMap R f a b fiberPoint)) 1 (principalHiggs v))

attribute [instance] SmoothReductionChartsAt.group

variable {R cover inv free onto transitive obj identify over K f}

variable {x : (onIntermediateCover R cover inv free onto transitive obj identify over K A).total.carrier}
  (P : SmoothReductionChartsAt R cover inv free onto transitive obj identify over K f x)

private theorem SmoothReductionChartsAt.represents :
    let ψ := compactFrameFiberMap R f P.a P.b
    writtenInExtChartAt J((D(A)).total) J((D(B)).total) x mapK =ᶠ[𝓝 (extChartAt J((D(A)).total) x x)]
      extChartAt J((D(B)).total) (mapK x) ∘
        compactReductionChart R cover inv free onto transitive obj identify over K B P.p₂ P.b P.lift P.gauge
          (ψ P.fiberPoint) ∘
        (fun q => (q.1,inFiberCoordinates ψ P.fiberPoint q.2)) ∘ P.coordinates := by
  let ψ := compactFrameFiberMap R f P.a P.b
  have hc : Tendsto P.coordinates (𝓝 (extChartAt J((D(A)).total) x x)) (𝓝 (P.point,0)) :=
    P.centered ▸ P.source_differentiates.continuousAt
  have hchart := (compactReductionChart_square R cover inv free onto transitive obj identify over K f
    P.p₁ P.p₂ P.equivariant P.a P.b P.lift P.gauge P.fiberPoint P.point).comp_tendsto hc
  filter_upwards [hchart,P.inverse] with z hz h
  change extChartAt J((D(B)).total) (mapK x)
    (mapK ((extChartAt J((D(A)).total) x).symm z)) = _
  rw [← h]
  exact congrArg (extChartAt J((D(B)).total) (mapK x)) hz

/-- Build the comparison of the actual pullback operators from smooth
product-frame data. The original suspended map is holomorphic in the
induced complex structures by comparison of their Dolbeault graphs. -/
def SmoothReductionChartsAt.toPrincipalMap :
    SmoothPrincipalMapAt (H := P.groupManifold) mapK x (compactFrameFiberMap R f P.a P.b) where
  fiberPoint := P.fiberPoint
  chart :=
    { sourceChart := P.coordinates
      targetChart := extChartAt J((D(B)).total) (mapK x) ∘
        compactReductionChart R cover inv free onto transitive obj identify over K
          B P.p₂ P.b P.lift P.gauge (compactFrameFiberMap R f P.a P.b P.fiberPoint)
      fiber := inFiberCoordinates (compactFrameFiberMap R f P.a P.b) P.fiberPoint
      sourceDerivative := P.sourceDerivative
      targetDerivative := P.targetDerivative
      fiberDerivative := mfderiv J(A.fiber) J(B.fiber) (compactFrameFiberMap R f P.a P.b) P.fiberPoint
      source_differentiates := P.source_differentiates
      target_differentiates := by
        rw [P.centered]
        simpa [inFiberCoordinates,decode_zero,encode_center] using P.target_differentiates
      fiber_differentiates := by
        rw [P.centered]
        exact inFiberCoordinates_hasFDerivAt _ _
      represents := P.represents
      continuous := (Suspension.continuous_mapFiber (E := E) f.map
        (fun h : K => equivariant_monodromy R f.admissible h.val) f.map.holomorphic.continuous).continuousAt
      sourceCoeff := fun v => mfderiv J(P.groupManifold) J(A.fiber)
        (compactFrameOrbit R A P.p₁ P.a P.fiberPoint) 1 (P.principalDbar v)
      targetCoeff := fun v => mfderiv J(P.groupManifold) J(B.fiber)
        (compactFrameOrbit R B P.p₂ P.b (compactFrameFiberMap R f P.a P.b P.fiberPoint)) 1 (P.principalDbar v)
      source_vertical := P.source_vertical
      target_vertical := P.target_vertical
      source_graph := P.source_graph
      target_graph := P.target_graph }
  centered := congrArg Prod.snd P.centered
  fiber_chart := rfl
  origin := 1
  orbit₁ := compactFrameOrbit R A P.p₁ P.a P.fiberPoint
  orbit₂ := compactFrameOrbit R B P.p₂ P.b (compactFrameFiberMap R f P.a P.b P.fiberPoint)
  orbit_center := compactFrameOrbit_one R A P.p₁ P.a P.fiberPoint
  equivariant := compactFrameOrbit_equivariant R f P.p₁ P.p₂ P.equivariant P.a P.b P.fiberPoint
  orbit_hol := P.orbit_hol
  principalDbar := P.principalDbar
  principalHiggs := P.principalHiggs
  sourceDbar := fun _ => rfl
  targetDbar := fun _ => rfl
  sourceTheta := P.source_theta
  targetTheta := P.target_theta

/-- Descend the actual map after proving both Higgs morphism equations
in the common smooth frames over the finite cover. -/
theorem commonHarmonicComparison_of_smoothReductionCharts
    (frames : ∀ x, Nonempty (SmoothReductionChartsAt R cover inv free onto transitive
      obj identify over K f x)) :
    CommonHarmonicComparison R cover inv free onto transitive obj identify over f := by
  let F' : HiggsMorphisms.Hom (D(A)) (D(B)) :=
    { map := ⟨mapK,fun x => (frames x).some.toPrincipalMap.holomorphicAt⟩
      over := by
        intro z
        induction z using Quotient.inductionOn with
        | _ v => rfl
      intertwines := fun x v => (frames x).some.toPrincipalMap.intertwines v }
  exact ⟨K,inferInstance,F',fun _ => rfl⟩

variable (frames : ∀ {A B : Object R} (f : A ⟶ B),
  ∃ (K : Subgroup Γ) (fin : K.FiniteIndex), letI := fin
    ∀ x, Nonempty (SmoothReductionChartsAt R cover inv free onto transitive obj identify over K f x))

include frames in
private theorem comparisonsFromSmoothReduction {A B : Object R} (f : A ⟶ B) :
    CommonHarmonicComparison R cover inv free onto transitive obj identify over f := by
  obtain ⟨K,fin,h⟩ := frames f
  letI := fin
  exact commonHarmonicComparison_of_smoothReductionCharts (K := K) h

/-- The functor of Proposition 5.22 with smooth common reduction
frames and representations of the principal operators. -/
abbrev simpsonFromSmoothReductions : Object R ⥤ HiggsMorphisms.Object S :=
  simpsonFromFiniteCovers R cover inv free onto transitive obj identify over
    (fun f => comparisonsFromSmoothReduction frames f)

theorem simpsonFromSmoothReductions_faithful (e : E) :
    (simpsonFromSmoothReductions (R := R) (cover := cover) (inv := inv)
      (free := free) (onto := onto) (transitive := transitive) (obj := obj)
      (identify := identify) (over := over) @frames).Faithful :=
  simpsonFromFiniteCovers_faithful R cover inv free onto transitive obj identify over
    (fun f => comparisonsFromSmoothReduction frames f) e

end NonlinearHodge.PaperGeometry.AdmissiblePresentations

