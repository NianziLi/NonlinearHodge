import NonlinearBKNMorphism.Geometry.Correspondence.PathReduction
import NonlinearBKNMorphism.Geometry.Correspondence.AssociatedMetric

/-!
# Fiberwise metric on the monodromy suspension

Given the equivariant orbit map of a compact reduction, its Hamiltonian
action, horizontal splitting and principal curvature, the local connection
charts yield a smooth connection and a closed inducing form on the path
quotient. In a reduced frame the fiber map is the inverse action of a
single group element along that fiber. This proves its complex linearity
and identifies the resulting metric with the descended orbit tensor.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42
open NonlinearBKNMorphism.Coupling NonlinearBKNMorphism.Coupling.Associated
open Filter

namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover

universe u z

attribute [local instance] structureAction tensorAction
local instance realModel (Y : ComplexManifold.{u}) : NormedSpace ℝ Y.model :=
  NormedSpace.restrictScalars ℝ ℂ Y.model
local instance realTower (Y : ComplexManifold.{u}) : IsScalarTower ℝ ℂ Y.model :=
  IsScalarTower.restrictScalars ℝ ℂ Y.model
local instance realManifold (Y : ComplexManifold.{u}) :
    IsManifold 𝓘(ℝ,Y.model) ∞ Y.carrier := Subfibrations.realAtlasOfComplex _ _

variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K)
    (form : SuspendedMetric.Tensor L.Y)

@[instance_reducible] private def quotientAction {G' : Type*} [Group G'] (K' : Subgroup G') :
    MulAction G' (G' ⧸ K') := inferInstance

local instance pathFiberMetricAction : MulAction L.G.Points (L.G.Points ⧸ stabilizer L form) :=
  quotientAction _

variable (H : PathCover K → L.G.Points ⧸ stabilizer L form)
    (equiv : ∀ γ : K.PiOne, ∀ p : PathCover K, H (γ • p) = L.ρ γ • H p)

local notation "G" => ReductiveGroup.Points (ReductiveOfKahlerType.G L)
local notation "K₀" => stabilizer L form
local notation "Y" => ComplexManifold.carrier (ReductiveOfKahlerType.Y L)
local notation "V" => ComplexManifold.model (ReductiveOfKahlerType.Y L)
local notation "B" => ComplexManifold.model (KahlerBase.S K)
local notation "S" => ComplexManifold.carrier (KahlerBase.S K)
local notation "X" => CoverAtlas.Space (atlas K) L
local notation "A" => B × V
local notation "D" => atlas K

theorem action_real (a : G) (y : Y) (v : V) :
    Global.D V V (fun t : Y => a • t) y v = SuspendedMetric.jac L.Y (a • ·) y v := by
  let p := chartAt V y y
  let f := (chartAt V (a • y)) ∘ (fun t : Y => a • t) ∘ (chartAt V y).symm
  have hc : MDifferentiableAt 𝓘(ℂ,V) 𝓘(ℂ,V) (fun t : Y => a • t) y := actionHol L a y
  have hr : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,V) (fun t : Y => a • t) y :=
    (real_smooth (actionHol L a) y).mdifferentiableAt (by simp)
  have h : DifferentiableWithinAt ℂ f (Set.range (id : V → V)) p :=
    hc.differentiableWithinAt_writtenInExtChartAt
  rw [Set.range_id,differentiableWithinAt_univ] at h
  unfold Global.D SuspendedMetric.jac mfderiv
  rw [ite_eq_left hr,ite_eq_left hc]
  change fderivWithin ℝ f (Set.range (id : V → V)) p v =
    fderivWithin ℂ f (Set.range (id : V → V)) p v
  rw [Set.range_id,fderivWithin_univ,fderivWithin_univ,(h.hasFDerivAt.restrictScalars ℝ).fderiv]
  rfl

variable {Z : Type z} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [TopologicalSpace (stabilizer L form)] [ChartedSpace Z (stabilizer L form)]

/-- The action and first-order data of the compact reduction. -/
structure ReductionData where
  action : HamiltonianAction K₀ Z Y V
  model : ∀ y v w, action.form y v w = (form.eval (y,v,w)).im
  lift : X → B →L[ℝ] A
  split : ∀ x b, Global.D A B ((D).project L) x (lift x b) = b
  curvature : B → B → Lifts K₀ (CompactFrames L form H equiv) Z

namespace ReductionData
variable {L form H equiv}
    (R : ReductionData L form H equiv (Z := Z))

theorem preserves (a : K₀) (y : Y) (v w : V) :
    R.action.form (a • y) (Global.D V V (fun t : Y => a • t) y v)
      (Global.D V V (fun t : Y => a • t) y w) = R.action.form y v w := by
  have ha : a.val ∈ metricStabilizer L.G L.Y L.action form := by
    rw [← sameStabilizer]
    exact a.property
  change R.action.form (a.val • y) (Global.D V V (fun t : Y => a.val • t) y v)
    (Global.D V V (fun t : Y => a.val • t) y w) = _
  rw [R.model,R.model,action_real,action_real]
  exact congrArg Complex.im (ha y v w)

variable [Nonempty L.Y.carrier]

/-- The underlying quotient, its compact reduction and the reference
action now come from the monodromy representation and the orbit map. -/
def associated : Coupling.Associated.Bundle K₀ Z Y V G (CompactFrames L form H equiv)
    (Frames L) S X A B where
  M := R.action
  R := orbitReduction L form H equiv
  o := Classical.arbitrary Y
  f := (D).project L
  q := associatedEquiv L
  lift := R.lift
  split := R.split
  curv := R.curvature
  act a := (real_smooth (actionHol L a.val)).mdifferentiable (by simp)
  preserves := R.preserves

variable [IsTopologicalGroup (stabilizer L form)] [CompactSpace (stabilizer L form)]
    [MeasurableSpace (stabilizer L form)] [BorelSpace (stabilizer L form)]
    [ContinuousSMul (stabilizer L form) L.Y.carrier] [FiniteDimensional ℝ Z]

local notation "bundleP" => CoverAtlas.bundle (atlas K) L (surjective K)
local notation "dev" => development K L

/-- Freezing the base freezes the frame. This computes the actual
Jacobian in the fiber direction in an arbitrary reduction chart. -/
theorem derivative (i : Chart R.associated) (p : PathCover K) (y : Y)
    (hy : (D).point L p y ∈ i.c.source) :
    ∃ g : G, g • form = HarmonicReduction.family form H p ∧
      i.fiber ((D).point L p y) = g⁻¹ • y ∧
      ∀ v, Global.D A V i.fiber ((D).point L p y) ((dev).vf p y v).val =
        SuspendedMetric.jac L.Y (g⁻¹ • ·) y v := by
  obtain ⟨g,hg,read⟩ :=
    frame_coordinate L form H equiv p (i.r (endpoint p)) (i.base (endpoint p))
  have hc : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,A) ((D).point L p) y :=
    ((dev).fiber_smooth p y).mdifferentiableAt (by simp)
  have germ : i.fiber ∘ (D).point L p =ᶠ[𝓝 y] (fun z : Y => g⁻¹ • z) := by
    filter_upwards [hc.continuousAt.eventually (i.c.open_source.eventually_mem hy)] with z hz
    exact (read z _).mp (i.represents _ hz)
  refine ⟨g,hg,germ.eq_of_nhds,fun v => ?_⟩
  have he := germ.mfderiv_eq (I := 𝓘(ℝ,V)) (I' := 𝓘(ℝ,V))
  rw [mfderiv_comp y (i.fiber_diff hy) hc] at he
  exact (DFunLike.congr_fun he v).trans (action_real L _ _ _)

theorem fiber_complex (i : Chart R.associated) (x : X) (hx : x ∈ i.c.source)
    (v : verticalSpace B V (bundleP).f x) :
    Global.D A V i.fiber x ((bundleP).J x v).val =
      Complex.I • Global.D A V i.fiber x v.val := by
  obtain ⟨p,y,rfl⟩ := (D).onto L x
  obtain ⟨g,_,_,hd⟩ := R.derivative i p y hx
  obtain ⟨a,rfl⟩ := (dev).vf_surjective p y v
  have h := congrArg (fun z : verticalSpace B V (bundleP).f ((dev).showPoint p y) =>
    Global.D A V i.fiber ((dev).showPoint p y) z.val) ((dev).vf_complex p y a).symm
  exact h.trans ((hd _).trans ((map_smul (SuspendedMetric.jac L.Y (g⁻¹ • ·) y)
    Complex.I a).trans (congrArg (fun t : V => Complex.I • t) (hd a).symm)))

variable (h : SuspendedMetric.Kahler L.Y form) (c : Chart.Cover R.associated)

/-- The model Kähler condition implies the remaining vertical
positivity and type identities. -/
def fiberModel : Hamiltonian.ReductionFrames.FiberModel (bundleP) c where
  hbase := rfl
  J _ := (Complex.I • (LinearMap.id : V →ₗ[ℂ] V)).restrictScalars ℝ
  hol x v := R.fiber_complex (c.atPoint x) x (c.mem x) v
  invariant y v w := by
    change R.action.form y (Complex.I • v) (Complex.I • w) = R.action.form y v w
    rw [R.model,R.model,h.smul, h.hermitian y (Complex.I • v), h.smul]
    simp [Complex.mul_re,Complex.mul_im]
    have e := congrArg Complex.im (h.hermitian y v w).symm
    simpa [Complex.star_def] using e
  positive y v hv := by
    change 0 < R.action.form y v (Complex.I • v)
    rw [R.model,h.smul]
    simpa using h.positive y v hv

/-- The metric on the actual monodromy quotient. -/
abbrev metric : FiberwiseKahlerMetric (bundleP) := (R.fiberModel h c).metric

theorem metric_in_lift (p : PathCover K) (y : Y) (v w : V) :
    (R.metric h c).omegaRel.form ((D).point L p y) ((dev).vf p y v) ((dev).vf p y w) =
      ((HarmonicReduction.family form H p).eval (y,v,w)).im := by
  let x := (D).point L p y
  obtain ⟨g,hg,hx,hd⟩ := R.derivative (c.atPoint x) p y (c.mem x)
  have he := (R.fiberModel h c).realizes.metric x ((dev).vf p y v) ((dev).vf p y w)
  refine he.trans ?_
  change R.action.form ((c.atPoint x).fiber ((D).point L p y))
    (Global.D A V (c.atPoint x).fiber ((D).point L p y) ((dev).vf p y v).val)
    (Global.D A V (c.atPoint x).fiber ((D).point L p y) ((dev).vf p y w).val) = _
  rw [R.model,hx,hd,hd]
  exact congrArg (fun t : SuspendedMetric.Tensor L.Y => (t.eval (y,v,w)).im) hg

/-- The actual connection of this compact reduction. -/
abbrev connection : Sections.RealConnection B V (bundleP).f :=
  (R.fiberModel h c).H

theorem closed_inducing :
    Subfibrations.SmoothTwo c.form ∧ Subfibrations.ClosedTwo c.form ∧
    Bochner.Induces (R.metric h c) (R.connection h c) (fun x =>
      Hamiltonian.bilinear (Global.val c.form x)) ∧
    Hamiltonian.PreservesFiberForm (R.metric h c) (R.connection h c) :=
  ⟨c.smooth,c.closed,(R.fiberModel h c).inducing,(R.fiberModel h c).preserves⟩

end ReductionData
end NonlinearBKNMorphism.Graphs.Suspension.PathCover

