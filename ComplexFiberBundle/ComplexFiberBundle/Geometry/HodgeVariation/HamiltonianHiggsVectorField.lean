import ComplexFiberBundle.Geometry.HodgeVariation.HiggsOrbitPoint
import ComplexFiberBundle.Geometry.HodgeVariation.HiggsGaugeTransport
import ComplexFiberBundle.Geometry.HodgeVariation.HiggsIntegralPolarization

noncomputable section

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent
open ComplexFiberBundle.Geometry.Energy.HiggsJets
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticInvariant
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticIntegral
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff Classical
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.Hilbert
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.Restriction
open ComplexFiberBundle.Geometry.HodgeVariation.HiggsEquation
open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHilbert

namespace ComplexFiberBundle.Geometry.HodgeVariation
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι L : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
variable {G Y : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [TopologicalSpace Y] [LieRing L] [LieAlgebra ℂ L] {n : ℕ} {C : GroupFrame G L n}
  {P : ComplexFiberBundle.Geometry.Energy.HiggsJets.Principal C j Y}

/-- Direct Hamiltonian identity for the raw integral `φ_μ = (1/4) ∫ κ(Φ ⊗ Φ) μ`
along every closed tangent direction `v ∈ ker(linearPart H)`. -/
theorem raw_integral_hamiltonian [T2Space X] [CompactSpace X] [FiniteDimensional ℂ L]
    (H : FixedPair P) {A : Type*} (U : AtlasPartition j A)
    (m : BeltramiRep j) (ξ : RealTangent j) (hm : classOf m = ξ)
    (v : (linearPart H).ker) :
    HasDerivAt (fun t : ℂ => integral H U m (t • v.val))
      (omegaB H (thetaClass H ξ) (tangent H v)) 0 := by
  rw [(hamiltonianHiggsVectorField.{0, _, _, _, _, _} ξ H).1]
  exact integral_derivative H U m ξ hm v

/-- Lemma 6.24 (`HamiltonianHiggsVectorField`):
For a fixed stable `G`-Higgs bundle `H` on a compact Riemann surface and any
Beltrami class `ξ = [m]`, the raw integral `φ_μ = (1/4) ∫ κ(Φ ⊗ Φ) μ` agrees
with `phiMu` on all curve solutions, its directional derivative along every
closed tangent vector `v ∈ ker(linearPart H)` equals `ω^B(Θ(ξ), tangent v)`,
and on the vertical tangent space `ι_{Θ(ξ)} Ω^B = d φ_μ`. The full coarse-chart derivative follows below. -/
theorem hamiltonianHiggsVectorFieldMain [T2Space X] [CompactSpace X] [FiniteDimensional ℂ L]
    (H : FixedPair P) {A : Type*} (U : AtlasPartition j A)
    (m : BeltramiRep j) (ξ : RealTangent j) (hm : classOf m = ξ) :
    (∀ Q : CurveSolution P,
      integral H U m (increment H Q) =
        phiMu P ξ (Quot.mk _ Q)) ∧
    (∀ v : (linearPart H).ker,
      HasDerivAt (fun t : ℂ => integral H U m (t • v.val))
        (omegaB H (thetaClass H ξ) (tangent H v)) 0) ∧
    omegaB H (thetaClass H ξ) = QuadraticIntegral.differential ξ H :=
  ⟨fun Q => integral_solution H U m ξ hm Q,
   fun v => raw_integral_hamiltonian H U m ξ hm v,
   (hamiltonianHiggsVectorField.{0, _, _, _, _, _} ξ H).1⟩

end ComplexFiberBundle.Geometry.HodgeVariation
end

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

variable {P E S G ι κ η Z F : Type*}
  [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {A : Atlas P E S G ι} {c : κ → OpenPartialHomeomorph S ℂ}
  {H : Charts G Z η} {e : η} {u v : FixedTensor ι E Z}
  {σ τ : ℂ → P} {z : ℂ} {a b : Z} {d : OpenPartialHomeomorph S ℂ}

variable {κ₀ : Type*} {D : Charts S (Fin 2 → ℝ) κ₀}

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

variable {j : CurveAtlas S κ} [IsTopologicalGroup G] {Q : Parameter}

set_option maxHeartbeats 2400000


open ComplexFiberBundle.Geometry.Energy.HiggsJets
open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticInvariant
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticIntegral
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing

variable [FiniteDimensional ℂ Z] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    {γ : ℂ → Q.Pts} {t : ℂ}

open FamilyParam

variable (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (ξ : RealTangent j) (C : GeometricChart (fixed F A j.e H e))

/-- L2678. Write chart vectors in the Dolbeault deformation quotient
of any representative. Compatibility is only tested on genuine
families. In particular no local lift of a coarse chart is required.
The tests use the Čech classes computed by differentiating the actual
transition functions and Higgs coefficients. -/
structure ChartTangents (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (C : GeometricChart (fixed F A j.e H e)) where
  read :
    letI := hc.chartRing
    letI := hc.chartAlgebra
    ∀ (x : C.D.Pts) (r : Subtype (stablePair A j.e H e F)),
      Quot.mk _ r = (C.c x).val →
      ∀ (l : CurveAtlas S (κ × ℂ)) (_ : Refines j l Prod.fst)
        (U : FramedAtlas A l H r.val) (n : ℕ) (B : Module.Basis (Fin n) ℂ Z),
        Coord C.D.dim → Vertical (U.asPair pr hc r.property.1 B)
  velocity :
    letI := hc.chartRing
    letI := hc.chartAlgebra
    ∀ (Q : Parameter) (w : Q.Pts → Fiber F A j.e H e)
      (γ : ℂ → Q.Pts) (t : ℂ) (hγ : DifferentiableAt ℂ (fun s => (γ s).val) t)
      (b : ℂ → C.D.Pts) (hb : ∀ᶠ s in 𝓝 t, C.c (b s) = w (γ s))
      (v : Coord C.D.dim), HasDerivAt (fun s => (b s).val) v t →
    ∀ (r : Q.Pts → Subtype (stablePair A j.e H e F)) (f : Frames Q (fun _ => P) κ Z)
      (hr : ∀ y, Quot.mk _ (r y) = (w y).val)
      (M : MovingFrames (j := j) r f (γ t)) (n : ℕ) (B : Module.Basis (Fin n) ℂ Z),
      read (b t) (r (γ t)) ((hr (γ t)).trans (congrArg Subtype.val hb.self_of_nhds.symm))
        M.l M.refines M.U n B v = (M.frameJet pr hc hγ B).tangent

/-- The specified vector field of L2748, independently of any pairing. -/
def ChartTheta (T : ChartTangents (j := j) pr hc C)
    (θ : C.D.Pts → Coord C.D.dim) : Prop :=
  letI := hc.chartRing
  letI := hc.chartAlgebra
  ∀ (x : C.D.Pts) (r : Subtype (stablePair A j.e H e F))
    (hr : Quot.mk _ r = (C.c x).val)
    (l : CurveAtlas S (κ × ℂ)) (R : Refines j l Prod.fst)
    (U : FramedAtlas A l H r.val) (n : ℕ) (B : Module.Basis (Fin n) ℂ Z),
    T.read x r hr l R U n B (θ x) =
      thetaClass (U.asPair pr hc r.property.1 B) (R.tangent ξ)

/-- L2750–53, the two-entry pairing, for arbitrary chart vectors. -/
def ChartOmega (T : ChartTangents (j := j) pr hc C)
    (Ω : C.D.Pts → Coord C.D.dim →L[ℂ] Coord C.D.dim →L[ℂ] ℂ) : Prop :=
  letI := hc.chartRing
  letI := hc.chartAlgebra
  ∀ (x : C.D.Pts) (r : Subtype (stablePair A j.e H e F))
    (hr : Quot.mk _ r = (C.c x).val)
    (l : CurveAtlas S (κ × ℂ)) (R : Refines j l Prod.fst)
    (U : FramedAtlas A l H r.val) (n : ℕ) (B : Module.Basis (Fin n) ℂ Z)
    (v u : Coord C.D.dim),
    Ω x v u = omegaB (U.asPair pr hc r.property.1 B)
      (T.read x r hr l R U n B v) (T.read x r hr l R U n B u)

variable (T : ChartTangents (j := j) pr hc C)
    (θ : C.D.Pts → Coord C.D.dim)
    (Ω : C.D.Pts → Coord C.D.dim →L[ℂ] Coord C.D.dim →L[ℂ] ℂ)
    (hθ : ChartTheta pr hc ξ C T θ) (hΩ : ChartOmega pr hc C T Ω)

include hθ hΩ in
omit [ConnectedSpace S] in
theorem chart_contraction_on_arc (x : C.D.Pts) (v : Coord C.D.dim) (d : ℂ)
    (hp : ((x,v),d) ∈ contractionTriples pr hc ξ C) :
    d = Ω x (θ x) v := by
  let := hc.chartRing
  let := hc.chartAlgebra
  obtain ⟨Q,w,γ,t,hγ,b,hb,hx,hv,r,f,hr,M,n,B,hd⟩ := hp
  change b t = x at hx
  subst x
  have he := (hr (γ t)).trans (congrArg Subtype.val hb.self_of_nhds.symm)
  rw [hΩ (b t) (r (γ t)) he M.l M.refines M.U n B,
    hθ (b t) (r (γ t)) he M.l M.refines M.U n B,
    T.velocity Q w γ t hγ b hb v hv r f hr M n B]
  exact hd

include hθ hΩ in
/-- The Hamiltonian identity in any coarse complex coordinate on the smooth locus.
The orbifold chart need have no particular dimension and need not
supply arcs of prescribed velocity above the tested point. -/
theorem chart_hamiltonian (hcθ : Continuous θ) (hcΩ : Continuous Ω)
    (x : C.D.Pts) (hx : HasOrbitChart (j := j) (C.c x)) :
    HasFDerivAt (chartPull C (fiberHamiltonian pr hc ξ)) (Ω x (θ x)) x.val := by
  obtain ⟨hd,he,_⟩ := orbit_point_hamiltonian pr hc ξ C x hx
  have ha : Continuous (fun y => Ω y (θ y)) := hcΩ.clm_apply hcθ
  have eq : contractedForm pr hc ξ C x (orbit_point_covered C x hx) = Ω x (θ x) := by
    apply ContinuousLinearMap.ext
    intro v
    exact value_of_closure ha (chart_contraction_on_arc pr hc ξ C T θ Ω hθ hΩ)
      ((he v _).mpr rfl)
  rwa [eq] at hd

include hθ hΩ in
/-- Pull back the covector to arbitrary real coordinates, in particular
to the marked product on a fixed fiber. No smooth choice of solution
representatives or holomorphicity of the real coordinate system enters. -/
theorem chart_hamiltonian_pullback (hcθ : Continuous θ) (hcΩ : Continuous Ω)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (w : W → Fiber F A j.e H e) (y : W)
    (b : W → C.D.Pts) (hb : DifferentiableAt ℝ (fun z => (b z).val) y)
    (hw : ∀ᶠ z in 𝓝 y, C.c (b z) = w z)
    (hx : HasOrbitChart (j := j) (w y)) :
    HasFDerivAt (fun z => fiberHamiltonian pr hc ξ (w z))
      (((Ω (b y) (θ (b y))).restrictScalars ℝ).comp
        (fderiv ℝ (fun z => (b z).val) y)) y := by
  have h := chart_hamiltonian pr hc ξ C T θ Ω hθ hΩ hcθ hcΩ (b y)
    (by rw [hw.self_of_nhds]; exact hx)
  apply ((h.restrictScalars ℝ).comp y hb.hasFDerivAt).congr_of_eventuallyEq
  filter_upwards [hw] with z hz
  rw [Function.comp_apply,chartPull_val,hz]

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
