import NonlinearBKNMorphism.Geometry.ClassicalBundles.MatrixPrincipal
import NonlinearBKNMorphism.Geometry.Correspondence.OrbitGenerator
import NonlinearBKNMorphism.Geometry.Correspondence.MatrixRealForm
import NonlinearBKNMorphism.Geometry.Correspondence.FaithfulFundamental
import NonlinearBKNMorphism.Geometry.Correspondence.PathFiberMetric

/-!
# Real fundamental fields and the complex orbit generator

The Hamiltonian convention differentiates the inverse action. Lift the
matrix velocity through the inverse inclusion of the compact subgroup,
so that a single real Lie algebra element works at every fiber point.
The analytic logarithm provides a common ambient extension of the orbit.
-/

noncomputable section
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open NonlinearBKNMorphism.Coupling NonlinearBKNMorphism.Coupling.Associated
open NonlinearBKNMorphism.Graphs.Suspension
open NonlinearBKNMorphism.Graphs.Suspension.PathCover
open Filter Set
open scoped Manifold ContDiff Topology

namespace NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup

/-- Holomorphicity of the actual embedding of the exponential atlas. -/
theorem matrixEmbed_holomorphic (G : ReductiveGroup) :
    MDifferentiable 𝓘(ℂ,G.Lie) 𝓘(ℂ,Slot G.n → ℂ) G.embed := by
  intro g
  refine ⟨G.embedding.continuous.continuousAt.continuousWithinAt,?_⟩
  exact (G.embed_chart_back g (G.matrixChart g g)).differentiableWithinAt

end NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup

namespace NonlinearBKNMorphism.ProjectiveMonodromy

universe u z

attribute [local instance] structureAction realModel realTower realManifold

variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K)
local notation "M" => (Slot L.G.n → ℂ)
local notation "V" => ComplexManifold.model (ReductiveOfKahlerType.Y L)
local notation "Y" => ComplexManifold.carrier (ReductiveOfKahlerType.Y L)
local notation "o" => L.G.coord 1

def ambientOrbit (y : Y) (w : M) := L.act (L.G.param 1 (L.G.logPatch.log w)) y

theorem ambientOrbit_coord (y : Y) (g : L.G.Points)
    (h : L.G.coord g ∈ L.G.logPatch.dom) :
    ambientOrbit L y (L.G.coord g) = L.act g y :=
  congrArg (fun x : L.G.MatrixCarrier => L.act x y) (L.G.logPatch.left g h)

theorem ambientOrbit_unit (y : Y) : ambientOrbit L y o = y := by
  rw [ambientOrbit_coord L y 1 L.G.logPatch.unit,ReductiveOfKahlerType.act,map_one]
  rfl

theorem ambientOrbit_D (y : Y) :
    MDifferentiableAt 𝓘(ℝ,M) 𝓘(ℝ,V) (ambientOrbit L y) o := by
  have h := (real_smooth (L.orbit_param_holomorphic 1 y)).mdifferentiable (by simp)
  have hd : DifferentiableAt ℝ L.G.logPatch.log o :=
    (L.G.logPatch.analytic _ L.G.logPatch.unit).differentiableAt.restrictScalars ℝ
  exact (h _).comp _ hd.mdifferentiableAt

theorem ambientOrbit_generator (v : L.G.Lie) (y : Y) :
    Global.D M V (ambientOrbit L y) o v.val = field L v y (chartAt V y y) := by
  let f := chartAt V y ∘ ambientOrbit L y
  have hh : MDifferentiableAt 𝓘(ℂ,M) 𝓘(ℂ,V) (ambientOrbit L y) o :=
    ((L.orbit_param_holomorphic 1 y) _).comp _
      (L.G.logPatch.analytic _ L.G.logPatch.unit).differentiableAt.mdifferentiableAt
  have hf : DifferentiableAt ℂ f o := by
    have he : ambientOrbit L y o ∈ (chartAt V y).source := by
      rw [ambientOrbit_unit]
      exact mem_chart_source _ _
    exact mdifferentiableAt_iff_differentiableAt.mp
      (((mdifferentiable_chart y).mdifferentiableAt he).comp _ hh)
  have he : Global.D M V (ambientOrbit L y) o v.val = fderiv ℂ f o v.val := by
    unfold Global.D mfderiv
    rw [ite_eq_left (ambientOrbit_D L y)]
    change fderivWithin ℝ (chartAt V (ambientOrbit L y o) ∘ ambientOrbit L y)
      (range (id : M → M)) o v.val = _
    rw [ambientOrbit_unit,range_id,fderivWithin_univ]
    exact DFunLike.congr_fun (hf.hasFDerivAt.restrictScalars ℝ).fderiv _
  let c := fun t : ℂ => L.G.ambientExp (t • v)
  have hc : HasDerivAt c v.val 0 := by
    have hd : HasDerivAt (fun t : ℂ => t • v) v 0 := by
      simpa using (hasDerivAt_id' (0 : ℂ)).smul_const v
    have hm : HasFDerivAt L.G.ambientExp L.G.Lie.subtypeL ((0:ℂ) • v) := by
      rw [zero_smul]
      exact L.G.ambientExp_deriv
    exact hm.comp_hasDerivAt 0 hd
  have hc₀ : c 0 = o := by simp only [c,zero_smul,L.G.ambientExp_zero]
  have h₀ : c 0 ∈ L.G.logPatch.dom := hc₀.symm ▸ L.G.logPatch.unit
  have hn : (fun t => chartAt V y (flow L v t y)) =ᶠ[𝓝 (0:ℂ)] f ∘ c := by
    filter_upwards [hc.continuousAt.eventually (L.G.logPatch.dom_open.eventually_mem h₀)]
      with t ht
    exact congrArg (chartAt V y) (ambientOrbit_coord L y (L.G.param 1 (t • v)) ht).symm
  have hd : HasFDerivAt f (fderiv ℂ f o) (c 0) := by rw [hc₀]; exact hf.hasFDerivAt
  have ht := (hd.comp_hasDerivAt 0 hc).congr_of_eventuallyEq hn
  rw [he,field,(chartAt V y).left_inv (mem_chart_source _ _)]
  exact ht.deriv.symm

variable (H : Subgroup L.G.Points)

def inverseCoord (k : H) := L.G.coord k.val⁻¹

theorem inverseCoord_one : inverseCoord L H 1 = o := by
  change L.G.coord (1 : L.G.Points)⁻¹ = _
  rw [inv_one]

theorem inverseCoord_injective : Function.Injective (inverseCoord L H) := by
  intro k h he
  exact Subtype.ext (inv_injective (L.G.coord_injective he))

variable {Z : Type z} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [TopologicalSpace H] [ChartedSpace Z H]

theorem inverseCoord_smooth
    (hH : ContMDiff 𝓘(ℝ,Z) 𝓘(ℝ,M) ∞ (fun k : H => L.G.coord k.val)) :
    ContMDiff 𝓘(ℝ,Z) 𝓘(ℝ,M) ∞ (inverseCoord L H) := by
  have he : inverseCoord L H = (L.G.swapBlocks.restrictScalars ℝ) ∘ (L.G.coord ∘ H.subtype) :=
    funext fun k => L.G.embed_inv k.val
  rw [he]
  exact (L.G.swapBlocks.restrictScalars ℝ).contDiff.contMDiff.comp hH

theorem field_eq_fundamental
    (hH : ContMDiff 𝓘(ℝ,Z) 𝓘(ℝ,M) ∞ (fun k : H => L.G.coord k.val))
    (v : L.G.Lie) (a : Z)
    (ha : Global.D Z M (inverseCoord L H) 1 a = v.val) (y : Y) :
    field L v y (chartAt V y y) = fundamental H Z V y a := by
  have hi := (inverseCoord_smooth (Z := Z) L H hH).mdifferentiable (by simp) 1
  have h₀ : inverseCoord L H 1 ∈ L.G.logPatch.dom := by
    rw [inverseCoord_one]
    exact L.G.logPatch.unit
  have he : (fun k : H => k⁻¹ • y) =ᶠ[𝓝 1] (ambientOrbit L y) ∘ (inverseCoord L H) := by
    filter_upwards [hi.continuousAt.eventually
      (L.G.logPatch.dom_open.eventually_mem h₀)] with k hk
    exact (ambientOrbit_coord L y k.val⁻¹ hk).symm
  have hd : MDifferentiableAt 𝓘(ℝ,M) 𝓘(ℝ,V) (ambientOrbit L y) (inverseCoord L H 1) := by
    rw [inverseCoord_one]
    exact ambientOrbit_D L y
  have h := DFunLike.congr_fun ((he.mfderiv_eq (I := 𝓘(ℝ,Z)) (I' := 𝓘(ℝ,V))).trans
    (mfderiv_comp 1 hd hi)) a
  refine (ambientOrbit_generator L v y).symm.trans ?_
  refine Eq.trans ?_ h.symm
  change Global.D M V (ambientOrbit L y) o v.val =
    Global.D M V (ambientOrbit L y) (inverseCoord L H 1)
      (Global.D Z M (inverseCoord L H) 1 a)
  rw [inverseCoord_one,ha]

variable [FiniteDimensional ℝ Z] [LieGroup 𝓘(ℝ,Z) ∞ H] [CompactSpace H]

/-- Every ambient velocity of a curve in the compact real subgroup is
represented by one and the same infinitesimal action on the whole fiber. -/
theorem exists_fundamental
    (hH : ContMDiff 𝓘(ℝ,Z) 𝓘(ℝ,M) ∞ (fun k : H => L.G.coord k.val))
    (v : L.G.Lie) (hv : L.G.Tangent H v.val) :
    ∃ a : Z, ∀ y, field L v y (chartAt V y y) = fundamental H Z V y a := by
  have hf := inverseCoord_smooth (Z := Z) L H hH
  have hi := inverseCoord_injective L H
  have he : Topology.IsEmbedding (inverseCoord L H) :=
    (hf.continuous.isClosedEmbedding hi).isEmbedding
  have hinj : Function.Injective (Global.D Z M (inverseCoord L H) 1) := by
    apply injective_of_translates hi (hf.mdifferentiable (by simp))
    intro k
    let A := L.G.ambientMul.flip (L.G.coord k.val⁻¹)
    refine ⟨A,(A.restrictScalars ℝ).differentiable.mdifferentiable _,?_⟩
    intro b
    change L.G.coord (k.val * b.val)⁻¹ = L.G.ambientMul (L.G.coord b.val⁻¹) (L.G.coord k.val⁻¹)
    rw [mul_inv_rev,L.G.ambientMul_coord]
  obtain ⟨c,hc,hk,hd⟩ := hv
  let q := fun t => (⟨c t,hk t⟩ : H)⁻¹
  have hq : q 0 = 1 := by
    have h : (⟨c 0,hk 0⟩ : H) = 1 := Subtype.ext hc
    rw [show q 0 = _ from congrArg Inv.inv h,inv_one]
  have hq' : HasDerivAt (fun t => inverseCoord L H (q t)) v.val 0 := by
    change HasDerivAt (fun t => L.G.coord (c t)⁻¹⁻¹) v.val 0
    simpa only [inv_inv] using hd
  obtain ⟨a,ha⟩ := (exists_curve_iff_mem_range (v := v.val) (hf 1) hinj he).mp ⟨q,hq,hq'⟩
  exact ⟨a,field_eq_fundamental (Z := Z) L H hH v a ha⟩

def matrixInclusion (k : H) : L.G.MatrixCarrier := k.val

/-- For the concrete matrix atlas only smoothness of the inclusion of the
compact subgroup in the complex group is required. -/
theorem exists_fundamental_of_matrix
    (hH : ContMDiff 𝓘(ℝ,Z) 𝓘(ℝ,L.G.Lie) ∞ (matrixInclusion L H))
    (v : L.G.Lie) (hv : L.G.Tangent H v.val) :
    ∃ a : Z, ∀ y, field L v y (chartAt V y y) = fundamental H Z V y a :=
  exists_fundamental (Z := Z) L H ((real_smooth L.G.matrixEmbed_holomorphic).comp hH) v hv

theorem exists_moment
    (hH : ContMDiff 𝓘(ℝ,Z) 𝓘(ℝ,M) ∞ (fun k : H => L.G.coord k.val))
    (v : L.G.Lie) (hv : L.G.Tangent H v.val)
    (A : HamiltonianAction H Z Y V) :
    ∃ a : Z, ∀ y (w : V), mfderiv 𝓘(ℝ,V) 𝓘(ℝ,ℝ) (fun z => A.μ z a) y w =
      -A.form y (field L v y (chartAt V y y)) w := by
  obtain ⟨a,ha⟩ := exists_fundamental (Z := Z) L H hH v hv
  refine ⟨a,fun y w => ?_⟩
  rw [ha]
  exact A.moment y a w

end NonlinearBKNMorphism.ProjectiveMonodromy

namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover

universe u z
attribute [local instance] structureAction tensorAction realModel realTower realManifold
open NonlinearBKNMorphism.ProjectiveMonodromy

variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K)
    (form : SuspendedMetric.Tensor L.Y)
    (H : PathCover K → L.G.Points ⧸ stabilizer L form)

@[instance_reducible] private def orbitQuotient {G' : Type*} [Group G'] (K' : Subgroup G') :
    MulAction G' (G' ⧸ K') := inferInstance

local instance orbitAction : MulAction L.G.Points (L.G.Points ⧸ stabilizer L form) :=
  orbitQuotient _

local notation "M" => (Slot L.G.n → ℂ)
local notation "V" => ComplexManifold.model (ReductiveOfKahlerType.Y L)
local notation "K₀" => stabilizer L form

namespace ReductionData

variable {L form H} {eqv : ∀ γ : K.PiOne, ∀ p : PathCover K, H (γ • p) = L.ρ γ • H p}
    {Z : Type z} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [TopologicalSpace (stabilizer L form)] [ChartedSpace Z (stabilizer L form)]
    [FiniteDimensional ℝ Z] [LieGroup 𝓘(ℝ,Z) ∞ (stabilizer L form)] [CompactSpace (stabilizer L form)]
    (R : ReductionData L form H eqv (Z := Z))

theorem field_moment_of_embedding
    (hH : ContMDiff 𝓘(ℝ,Z) 𝓘(ℝ,M) ∞ (L.G.coord ∘ (K₀).subtype))
    (v : L.G.Lie) (hv : L.G.Tangent (metricStabilizer L.G L.Y L.action form) v.val) :
    ∃ a : Z, ∀ y (w : V), mfderiv 𝓘(ℝ,V) 𝓘(ℝ,ℝ) (fun z => R.action.μ z a) y w =
      -(form.eval (y,field L v y (chartAt V y y),w)).im := by
  rw [← sameStabilizer L form] at hv
  obtain ⟨a,ha⟩ := exists_moment (Z := Z) L K₀ hH v hv R.action
  refine ⟨a,fun y w => ?_⟩
  exact (ha y w).trans (congrArg Neg.neg (R.model y _ w))

theorem field_moment_matrix
    (hH : ContMDiff 𝓘(ℝ,Z) 𝓘(ℝ,L.G.Lie) ∞ (matrixInclusion L K₀))
    (v : L.G.Lie) (hv : L.G.Tangent (metricStabilizer L.G L.Y L.action form) v.val) :
    ∃ a : Z, ∀ y (w : V), mfderiv 𝓘(ℝ,V) 𝓘(ℝ,ℝ) (fun z => R.action.μ z a) y w =
      -(form.eval (y,field L v y (chartAt V y y),w)).im :=
  R.field_moment_of_embedding ((real_smooth L.G.matrixEmbed_holomorphic).comp hH) v hv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace L.G.Points] [ChartedSpace E L.G.Points]
    [IsManifold 𝓘(ℂ,E) 1 L.G.Points]

/-- With the matrix presentation used by the Cartan equations, the
Hamiltonian identity holds on the fiber for the original orbit generator. -/
theorem field_moment
    (hcoord : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,M) L.G.coord)
    (hH : ContMDiff 𝓘(ℝ,Z) 𝓘(ℝ,E) ∞ (fun k : K₀ => k.val))
    (v : L.G.Lie) (hv : L.G.Tangent (metricStabilizer L.G L.Y L.action form) v.val) :
    ∃ a : Z, ∀ y (w : V), mfderiv 𝓘(ℝ,V) 𝓘(ℝ,ℝ) (fun z => R.action.μ z a) y w =
      -(form.eval (y,field L v y (chartAt V y y),w)).im :=
  R.field_moment_of_embedding ((real_smooth hcoord).comp hH) v hv

/-- The real comoment corresponding to the holomorphic orbit generator
is a smooth Hamiltonian on the actual reference manifold. -/
theorem exists_hamiltonian
    (hcoord : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,M) L.G.coord)
    (hH : ContMDiff 𝓘(ℝ,Z) 𝓘(ℝ,E) ∞ (fun k : K₀ => k.val))
    (v : L.G.Lie) (hv : L.G.Tangent (metricStabilizer L.G L.Y L.action form) v.val) :
    ∃ a : Z, ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ (fun z => R.action.μ z a) ∧
      ∀ y (w : V), mfderiv 𝓘(ℝ,V) 𝓘(ℝ,ℝ) (fun z => R.action.μ z a) y w =
        -(form.eval (y,field L v y (chartAt V y y),w)).im := by
  obtain ⟨a,ha⟩ := R.field_moment hcoord hH v hv
  exact ⟨a,R.action.smooth.clm_apply contMDiff_const,ha⟩

end ReductionData

end NonlinearBKNMorphism.Graphs.Suspension.PathCover
