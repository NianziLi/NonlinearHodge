import ComplexFiberBundle.Geometry.HodgeVariation.SliceHarmonicNorm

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
open ComplexFiberBundle.Geometry.Energy
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection.Product
namespace ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]

open BeltramiEnergy Set Dirichlet Dirichlet.Reduction
open Dirichlet.Reduction.Harmonic Dirichlet.Parametric MetricJet

open HiggsJets HiggsJets.QuadraticInvariant HiggsJets.QuadraticIntegral
open ProductVariation


variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Joint local regularity on individual curve charts suffices for
regularity of the weighted integral at a given parameter. -/
theorem weighted_smooth (N : Partition j) {f : V → ι → ℂ → ℝ} {y : V}
    (hf : ∀ i z, z ∈ (j.e i).target →
      ContDiffAt ℝ ∞ (fun p : V × ℂ => f p.1 i p.2) (y,z)) :
    ContDiffAt ℝ ∞ (fun t => N.integral (f t)) y := by
  rw [contDiffAt_infty]
  intro n
  unfold Partition.integral
  apply ContDiffAt.sum
  intro a _
  let L := fun t z => N.wt a z * f t (N.win a).idx z
  have hN : IsOpen {p | ContDiffAt ℝ n (Function.uncurry L) p} :=
    isOpen_iff_mem_nhds.mpr fun p (hp : ContDiffAt ℝ n (Function.uncurry L) p) =>
      hp.eventually (by simp)
  have hin : ({y} : Set V) ×ˢ N.support a ⊆ {p | ContDiffAt ℝ n (Function.uncurry L) p} := by
    rintro ⟨t,z⟩ ⟨ht,hz⟩
    change t = y at ht
    subst t
    have hw : ContDiffAt ℝ n (N.wt a) z :=
      (N.smoothWeight a _ z (N.inside a hz)).of_le (by simp)
    exact (hw.comp (y,z) contDiffAt_snd).mul (contDiffAt_infty.mp (hf _ _ (N.inside a hz)) n)
  obtain ⟨U,R,hU,_,hy,hR,h⟩ :=
    generalized_tube_lemma isCompact_singleton (N.compact a) hN hin
  have hd : ContDiffOn ℝ n (Function.uncurry L) (U ×ˢ N.support a) := by
    intro p hp
    exact (show ContDiffAt ℝ n (Function.uncurry L) p from
      h ⟨hp.1,hR hp.2⟩).contDiffWithinAt
  have hI := ContDiffOn.parametric_integral (μ := volume) (f := L) (n := n)
    hU (N.compact a) Subset.rfl hd (N.compact a).measure_lt_top.ne
  exact hI.contDiffAt (hU.mem_nhds (hy (mem_singleton y)))

/-- Read each coefficient in the algebraic dual. No norm or auxiliary
metric on the Lie algebra is used. -/
def SmoothField (j : CurveAtlas X ι) (y : V) (a : V → ι → ℂ → L) : Prop :=
  ∀ i z, z ∈ (j.e i).target → ∀ l : L →ₗ[ℂ] ℂ,
    ContDiffAt ℝ ∞ (fun p : V × ℂ => l (a p.1 i p.2)) (y,z)

theorem smooth_killing {y : V} {a b : V → ι → ℂ → L}
    (ha : SmoothField j y a) (hb : SmoothField j y b)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    ContDiffAt ℝ ∞ (fun p : V × ℂ => (kill (a p.1 i p.2) (b p.1 i p.2)).re) (y,z) := by
  let e := Module.finBasis ℂ L
  let f := fun p : V × ℂ => kill (a p.1 i p.2) (b p.1 i p.2)
  have h : f = fun p => ∑ k, e.coord k (a p.1 i p.2) * kill (e k) (b p.1 i p.2) :=
    funext fun _ => killing_expansion _ _
  apply Complex.reCLM.contDiff.contDiffAt.comp (f := f) (y,z)
  rw [h]
  refine ContDiffAt.sum fun k _ => ?_
  exact (ha i z hz (e.coord k)).mul (hb i z hz (LieModule.traceForm ℂ L L (e k)))

variable {M W : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem frame_integral_smooth (F : Family M j) (N : Partition j)
    {a b : M × W → ι → ℂ → L}
    (ha : SmoothField j (0,0) a) (hb : SmoothField j (0,0) b) :
    ContDiffAt ℝ ∞ (fun v => N.integral (frameDensity F a b v)) (0,0) := by
  refine weighted_smooth N (f := frameDensity F a b) ?_
  intro i z hz
  have hc : ContDiffAt ℝ ∞ (fun p : (M × W) × ℂ => (F.m p.1.1).v i p.2) ((0,0),z) :=
    by
      have hs : ContDiffAt ℝ ∞ (fun p : M × ℂ => (F.m p.1).v i p.2) (0,z) :=
        F.smooth i z hz
      exact hs.comp (f := fun p : (M × W) × ℂ => (p.1.1,p.2)) ((0,0),z)
        (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have hg : ContDiffAt ℝ ∞ (fun p : (M × W) × ℂ => (beltrami F p.1.1).v i p.2) ((0,0),z) :=
    contDiffAt_const.mul hc
  have hd : ContDiffAt ℝ ∞ (fun p : (M × W) × ℂ => det ((beltrami F p.1.1).v i p.2)) ((0,0),z) := by
    simp only [det, Complex.normSq_apply]
    have hr := Complex.reCLM.contDiff.contDiffAt.comp _ hg
    have hi := Complex.imCLM.contDiff.contDiffAt.comp _ hg
    exact contDiffAt_const.sub ((hr.mul hr).add (hi.mul hi))
  exact (contDiffAt_const.mul hd).mul (smooth_killing ha hb i z hz)

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {a : U → ι → ℂ → L} {u : U}

/-- Smooth dependence of the Cartan involution is read on fixed vectors,
as in the local harmonic metric in CTW, proof of Theorem 4.23. -/
def SmoothAdjoint (j : CurveAtlas X ι) (u : U)
    (τ : U → ι → ℂ → L →ₛₗ[starRingEnd ℂ] L) : Prop :=
  ∀ v : L, SmoothField j u (fun y i z => τ y i z v)

omit [FiniteDimensional ℂ L] in
theorem SmoothField.regular (ha : SmoothField j u a) : RegularField j u a :=
  fun i z hz l => (ha i z hz l).of_le (by simp)

omit [FiniteDimensional ℂ L] in
theorem SmoothAdjoint.regular {τ : U → ι → ℂ → L →ₛₗ[starRingEnd ℂ] L}
    (hτ : SmoothAdjoint j u τ) : RegularAdjoint j u τ :=
  fun v => (hτ v).regular

theorem SmoothAdjoint.apply {τ : U → ι → ℂ → L →ₛₗ[starRingEnd ℂ] L}
    (hτ : SmoothAdjoint j u τ) (ha : SmoothField j u a) :
    SmoothField j u (fun y i z => τ y i z (a y i z)) := by
  intro i z hz l
  let B := Module.finBasis ℂ L
  have e (p : U × ℂ) : l (τ p.1 i p.2 (a p.1 i p.2)) =
      ∑ k, conj (B.coord k (a p.1 i p.2)) * l (τ p.1 i p.2 (B k)) := by
    conv_lhs => rw [← B.sum_repr (a p.1 i p.2)]
    simp only [map_sum,map_smulₛₗ,smul_eq_mul,RingHom.id_apply]
    rfl
  rw [funext e]
  refine ContDiffAt.sum fun k _ => ?_
  exact (Complex.conjCLE.contDiff.contDiffAt.comp _ (ha i z hz (B.coord k))).mul
    (hτ (B k) i z hz l)

omit [FiniteDimensional ℂ L] in
theorem SmoothField.comp (h : SmoothField j u a)
    {v : V} {T : V → U} (hT : T v = u) (dT : ContDiffAt ℝ ∞ T v) :
    SmoothField j v (a ∘ T) := by
  subst u
  intro i z hz l
  exact (h i z hz l).comp (f := fun p : V × ℂ => (T p.1,p.2)) (v,z)
    ((dT.comp (v,z) contDiffAt_fst).prodMk contDiffAt_snd)

variable [T2Space X] [CompactSpace X] [ConnectedSpace X]
    {G Y : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [TopologicalSpace Y]
    {n : ℕ} {g₀ : GroupFrame G L n}
    {Qw : W → Principal g₀ j Y}
    {Pw : ∀ w, HiggsData (Qw w).adjoint}
    {Dw : ∀ w, PrincipalJet (Qw w).adjoint}

theorem actual_smooth_harmonic_norm (N : Partition j)
    {F : Family M j} {c : ∀ w, HitchinConnection (Pw w) (Dw w)}
    {a b : M × W → ι → ℂ → L}
    (hs : ∀ᶠ v in 𝓝 (0,0), ReadsSolution F c a b v)
    (ha : SmoothField j (0,0) a) (hb : SmoothField j (0,0) b) :
    coversBase (harmonicPoint F c) ∧
    ContDiffAt ℝ ∞ (productEnergy N (harmonicPoint F c)) (0,0) := by
  have he := hs.mono fun _ h => h.energy N
  constructor
  · rw [nhds_prod_eq] at he
    obtain ⟨U,hU,V,hV,h⟩ := Filter.mem_prod_iff.mp he
    filter_upwards [hV] with w hw
    filter_upwards [hU] with m hm
    exact (h (show (m,w) ∈ U ×ˢ V from ⟨hm,hw⟩)).1
  · exact (frame_integral_smooth F N ha hb).congr_of_eventuallyEq
      (he.mono fun _ h => h.2)

/-- The unchosen pointwise harmonic equation and the smooth slice
coefficients imply the two analytic hypotheses used in the product
formula. In particular the choice of point need not be differentiable. -/
theorem slice_smooth_harmonic_norm (N : Partition j)
    {F : Family M j} {c : ∀ w, HitchinConnection (Pw w) (Dw w)}
    {τ : U → ι → ℂ → L →ₛₗ[starRingEnd ℂ] L}
    {T : M × W → U} (hT : T (0,0) = u) (dT : ContDiffAt ℝ ∞ T (0,0))
    (ha : SmoothField j u a) (hτ : SmoothAdjoint j u τ)
    (hs : ∀ᶠ v in 𝓝 (0,0), ReadsSolution F c (a ∘ T)
      ((fun y i z => τ y i z (a y i z)) ∘ T) v) :
    coversBase (harmonicPoint F c) ∧
    ContDiffAt ℝ ∞ (productEnergy N (harmonicPoint F c)) (0,0) := by
  exact actual_smooth_harmonic_norm N hs (ha.comp hT dT) ((hτ.apply ha).comp hT dT)

end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
end
