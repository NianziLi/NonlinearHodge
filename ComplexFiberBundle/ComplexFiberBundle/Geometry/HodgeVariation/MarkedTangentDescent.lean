import ComplexFiberBundle.Geometry.HodgeVariation.MarkedCharacterReading
import ComplexFiberBundle.Geometry.HodgeVariation.CharacterAtlas

noncomputable section
open Complex LieAlgebra Filter MeasureTheory
open scoped Manifold ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative
open ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses
open ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer.MovingReduction
namespace ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
open BeltramiEnergy Set Dirichlet Dirichlet.Reduction
open Dirichlet.Reduction.Harmonic Dirichlet.Parametric MetricJet
namespace Connection
open HiggsJets HiggsJets.QuadraticInvariant HiggsJets.QuadraticIntegral
open Horizontal
open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent
open ComplexFiberBundle.Geometry.Energy.VerticalHarmonic
open Mixed
open ComplexFiberBundle.Geometry.HodgeVariation.JointComparison
open ComplexFiberBundle.Geometry.HodgeVariation.MarkedHolonomyTangent
open ComplexFiberBundle.Geometry.HodgeVariation.ParallelConnectionVariation
open ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicLiftFlatClass
open ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicLiftFlatClass.ReducedSurface
open NzLean.VariationNonabelianHodgeStructure.LiftComparison
open NonlinearHodge.PaperGeometry.ComplexConnections
open NonlinearHodge.PaperGeometry.SemisimpleEnergy
open GaugeEnergy
namespace Product
open NonlinearHodge.PaperGeometry
namespace JointTangent
open ComplexFiberBundle.Geometry.HodgeVariation
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
open ProductVariation

universe u v b c
variable {S : ComplexManifold.{u}} {Drel : HiggsMorphisms.Object S}
    {x : Drel.total.carrier} {M : Type b} {W : Type c}
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Local geometric model of a centered marked chart. The data are
a Hitchin family, the potential and the two marked comparisons of
Proposition 6.29, a fiberwise biholomorphic map over the base
classification, and the identification of the relative KS action by
the Rees residue in those frames. No comparison of horizontal lifts
or of metrics on overlaps is included. -/
inductive FromHitchin (Drel : HiggsMorphisms.Object S) (x : Drel.total.carrier) :
    CharacterChart Drel M W → Prop where
  | marked [FiniteDimensional ℝ W]
    {X ι : Type v} [TopologicalSpace X] {j : CurveAtlas X ι}
    {L : Type v} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    [T2Space X] [CompactSpace X] [ConnectedSpace X]
    {G Y : Type v} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [TopologicalSpace Y]
    {n : ℕ} {g₀ : GroupFrame G L n} {p : X} {κ : Type v} {N : ParallelCover X p κ}
    {Z : Type v} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedSpace ℂ Z] [IsScalarTower ℝ ℂ Z] [FiniteDimensional ℝ Z]
    [ChartedSpace Z G] [LieGroup 𝓘(ℂ, Z) ∞ G]
    {K : CompactForm Z G} {i : M →L[ℝ] M} {a : W → W →L[ℝ] W}
    {T : ComplexManifold.{u}} {J : HiggsMorphisms.Object T}
    {φ : ComplexManifold.HolomorphicMap S T}
    {f : ComplexManifold.HolomorphicMap Drel.total J.total}
    {Z₀ E₀ F₀ ι₀ ι₁ ι₂ : Type v} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [NormedAddCommGroup Z₀] [NormedSpace ℂ Z₀] [FiniteDimensional ℂ Z₀]
    [NormedAddCommGroup F₀] [NormedSpace ℂ F₀]
    {A₀ : OrbitDefect.Atlas Y E₀ X G ι₀} {D₀ : OrbitDefect.Charts X (Fin 2 → ℝ) ι₁}
    {H₀ : OrbitDefect.Charts G Z₀ ι₂} {e₀ : ι₂}
    {pr : OrbitDefect.Principal A₀ D₀ H₀} {hc : OrbitDefect.ComplexSemisimple H₀ e₀}
    {χ : GeometricChart (OrbitDefect.Marked.fixed F₀ A₀ j.e H₀ e₀)}
    {Qw : W → Principal g₀ j Y} {Pw : ∀ w, HiggsData (Qw w).adjoint}
    {Dw : ∀ w, PrincipalJet (Qw w).adjoint} {c₁ : ∀ w, HitchinConnection (Pw w) (Dw w)}
    {F : Family M j} (N₀ : Partition j) (K₁ : ∀ w, M → Parametric.Point F (c₁ w))
    (k : ProductCoordinates (c₁ 0) M W)
    {U : Transport X G} (B₀ : Frames Z N U (ofHitchin (c₁ 0)))
    (R : ReducedSurface Z N U K) (hm : k.Marked B₀ R)
    (hk : coversBase K₁)
    (hE : ContDiffAt ℝ 2 (productEnergy N₀ K₁) (0,0))
    (hb : ∀ m, baseEquiv j (classOf (direction F m)) = k.base m)
    (hi : ∀ m, k.base (i m) = I • k.base m)
    (hp : k.Potential (productEnergy N₀ K₁) i a)
    (hf : ChartComparison (c₁ := c₁) k pr hc χ) (ha : Rotation (c₁ := c₁) k a)
    (hd : DifferentiableAt ℝ a 0)
    (cover : VerticalChange.CoveredBy Drel J φ f)
    (inv : VerticalChange.FiberInverse cover x)
    (d : JointTangent J (f x) (c₁ 0)) (hθ : d.IsTheta)
    (hr : ∀ μ, d.IsSectionResidue (VerticalChange.ofFiberInverse cover inv)
      μ (verticalHiggs Drel x μ)) :
    FromHitchin Drel x (d.character k (VerticalChange.ofFiberInverse cover inv)
      (i := i) hE hd)

theorem FromHitchin.local_result {q : CharacterChart Drel M W}
    (h : FromHitchin Drel x q) :
    ∃ s : NativeReconstruction Drel x, q.Reads s ∧ s.Laws := by
  cases h with
  | marked N₀ K₁ k B₀ R hm hk hE hb hi hp hf ha hd cover inv d hθ hr =>
    obtain ⟨_,⟨s,hs,_⟩,law⟩ := residualSemisimpleReconstruction N₀ K₁ k B₀ R hm hk hE hb hi hp hf
      ha hd cover inv d hθ
    exact ⟨s,d.character_reads k hp _ hE hd ha hs,(law s hs).mpr hr⟩


/-- Extend the marking derivative on a restricted base chart to
the tangent under consideration by the differential of the restriction
identification. More generally, arbitrary base differentials are allowed. -/
def restrictionChart {U : ComplexManifold.{u}} {F : HiggsMorphisms.Object U}
    {y : F.total.carrier} (p : VerticalChange Drel x F y) (q : CharacterChart F M W) :
    CharacterChart Drel M W where
  rate := q.rate.comp (p.total.restrictScalars ℝ)
  energy := q.energy
  baseI := q.baseI
  fiberA := q.fiberA
  smoothE := q.smoothE
  smoothA := q.smoothA

/-- The holomorphic comparison in FromHitchin is only required on
a local restriction. Here p is the identification of tangents with
the restricted submersion and t is the ordinary restriction rule for
the Higgs tensor. -/
def HasLocalModel (Drel : HiggsMorphisms.Object S) (x : Drel.total.carrier)
    (q : CharacterChart Drel M W) : Prop :=
  ∃ (U : ComplexManifold.{u}) (F : HiggsMorphisms.Object U) (y : F.total.carrier)
    (p : VerticalChange Drel x F y) (q₀ : CharacterChart F M W),
    FromHitchin.{u,v,b,c} F y q₀ ∧ q = restrictionChart p q₀ ∧
    ∀ μ : S.model, p.total (Drel.theta x μ) = F.theta y (p.base μ)

theorem HasLocalModel.realize {q : CharacterChart Drel M W} (h : HasLocalModel Drel x q) :
    ∃ s : NativeReconstruction Drel x, q.Reads s ∧ s.Laws := by
  obtain ⟨U,F,y,p,q₀,h₀,rfl,ht⟩ := h
  obtain ⟨r,hr,hl⟩ := h₀.local_result
  obtain ⟨σ⟩ := VerticalChange.reference Drel x
  have hm := p.pull_match σ r
  refine ⟨p.pull σ r,?_,p.pull_laws σ r hl ht⟩
  constructor
  · intro μ
    change q₀.rate (p.total ((p.pull σ r).gm.val μ)) = 0
    erw [hm.gm,hr.stationary]
  · intro v
    change q₀.rate (p.total ((p.pull σ r).A v).val) = q₀.fiberA 0 (q₀.rate (p.total v.val))
    erw [p.vertical,p.vertical,hm.A,hr.rotation]
  · intro v w
    change r.metric (p.vert v) (p.vert w) =
      q₀.form (q₀.rate (p.total v.val)) (q₀.rate (p.total ((p.pull σ r).A w).val))
    erw [p.vertical,p.vertical,hm.A,hr.metric]

universe a
variable {ι : Type a} {P : ι → Type b} {Y : ι → Type c}
    [∀ i, NormedAddCommGroup (P i)] [∀ i, NormedSpace ℝ (P i)]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)]

/-- Pointwise global descent on the relative tangent sequence for any
cover by marked energy charts of this type. For Theorem 6.32 one
must still construct such an atlas on the relative moduli and identify
the comparison with the de Rham bundle. -/
theorem marked_tangent_descent (A : CharacterChart.Atlas Drel ι P Y)
    (h : ∀ i x (hx : x ∈ A.domain i), HasLocalModel Drel x (A.chart i x hx)) :
    ∃! r : ∀ x, NativeReconstruction Drel x,
      (∀ x, (r x).Laws) ∧ ∀ i x (hx : x ∈ A.domain i), (A.chart i x hx).Reads (r x) :=
  A.descend fun i x hx => (h i x hx).realize

end JointTangent

end Product
end Connection
end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
