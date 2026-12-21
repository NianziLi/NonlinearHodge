import NonlinearBKNMorphism.Geometry.Subfibrations.HolomorphicRegularity
import NonlinearBKNMorphism.Geometry.FlatBundles.TransverseLinearSliceThroughPoint
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The ramification locus in Remark 5.2(i)

The local equation of the critical set is a complex Jacobian determinant.
The models of the domain and the base may be different normed spaces.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.CompactBranch

open Set Filter Topology NonlinearHodge.PaperGeometry
open scoped Manifold ContDiff

variable {D B T S : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [TopologicalSpace T] [ChartedSpace D T] [IsManifold 𝓘(ℂ,D) 1 T]
    [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    {p : T → S} (hp : MDifferentiable 𝓘(ℂ,D) 𝓘(ℂ,B) p)

local notation "I₁" => 𝓘(ℂ,D)
local notation "I₂" => 𝓘(ℂ,B)

/-- Critical points of the projection, defined without choosing frames. -/
def ramification (D B : Type*) [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [ChartedSpace D T] [ChartedSpace B S]
    (p : T → S) : Set T :=
  {x | ¬ Function.Bijective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,B) p x)}

/-- The branch values downstairs. -/
def branch (D B : Type*) [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [ChartedSpace D T] [ChartedSpace B S]
    (p : T → S) : Set S :=
  p '' ramification D B p

/-- A single local equation in the preferred complex chart. -/
def LocallyPrincipal (D : Type*) [NormedAddCommGroup D] [NormedSpace ℂ D]
    [ChartedSpace D T] (R : Set T) : Prop :=
  ∀ x : T, ∃ g : D → ℂ, AnalyticAt ℂ g (chartAt D x x) ∧
    ∀ᶠ y in 𝓝 x, y ∈ R ↔ g (chartAt D x y) = 0

section Coordinates

variable (a : T) (c : S)

def domain (D B : Type*) [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [ChartedSpace D T] [ChartedSpace B S]
    (p : T → S) (a : T) (c : S) : Set D :=
  (chartAt D a).target ∩ (chartAt D a).symm ⁻¹' (p ⁻¹' (chartAt B c).source)

def expression (D B : Type*) [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [ChartedSpace D T] [ChartedSpace B S]
    (p : T → S) (a : T) (c : S) : D → B :=
  chartAt B c ∘ p ∘ (chartAt D a).symm

omit [FiniteDimensional ℂ D] [FiniteDimensional ℂ B] [IsManifold I₁ 1 T] [IsManifold I₂ 1 S] in
include hp in
theorem domain_open : IsOpen (domain D B p a c) :=
  (chartAt D a).symm.isOpen_inter_preimage
    ((chartAt B c).open_source.preimage hp.continuous)

omit [FiniteDimensional ℂ D] [FiniteDimensional ℂ B] in
include hp in
theorem expression_hol {z : D} (hz : z ∈ domain D B p a c) :
    DifferentiableAt ℂ (expression D B p a c) z := by
  have ha := (mdifferentiable_chart (I := I₁) a).mdifferentiableAt_symm hz.1
  have hc := (mdifferentiable_chart (I := I₂) c).mdifferentiableAt hz.2
  exact (hc.comp z ((hp _).comp z ha)).differentiableAt

include hp in
theorem expression_analytic : AnalyticOnNhd ℂ (expression D B p a c) (domain D B p a c) := by
  let _ := FiniteDimensional.completeSpace ℂ B
  exact MultiComplexRegularity.differentiableOn_analyticOnNhd (domain_open hp a c)
    (fun z hz => (expression_hol hp a c hz).differentiableWithinAt)

omit [FiniteDimensional ℂ D] [FiniteDimensional ℂ B] in
include hp in
theorem expression_regular {z : D} (hz : z ∈ domain D B p a c) :
    Function.Bijective (fderiv ℂ (expression D B p a c) z) ↔
      (chartAt D a).symm z ∉ ramification D B p := by
  have ha := (mdifferentiable_chart (I := I₁) a).mdifferentiableAt_symm hz.1
  have hc := (mdifferentiable_chart (I := I₂) c).mdifferentiableAt hz.2
  have h := mfderiv_comp z hc ((hp _).comp z ha)
  rw [mfderiv_comp z (hp _) ha] at h
  have hb : Function.Bijective (mfderiv I₁ I₂ (expression D B p a c) z) ↔
      Function.Bijective (fderiv ℂ (expression D B p a c) z) := by
    rw [mfderiv_eq_fderiv]
    exact (Function.Bijective.of_comp_iff'
      ((NormedSpace.fromTangentSpace (𝕜 := ℂ) (expression D B p a c z)).symm.bijective) _).trans
      (Function.Bijective.of_comp_iff _ ((NormedSpace.fromTangentSpace (𝕜 := ℂ) z).bijective))
  rw [← hb]
  unfold expression
  rw [h]
  simp only [ramification,mem_ofPred_eq,not_not]
  exact (Function.Bijective.of_comp_iff'
    ((mdifferentiable_chart (I := I₂) c).mfderiv_bijective hz.2) _).trans
    (Function.Bijective.of_comp_iff _
      ((mdifferentiable_chart (I := I₁) a).symm.mfderiv_bijective hz.1))

end Coordinates

theorem det_differentiable :
    Differentiable ℂ (fun L : D →L[ℂ] D => LinearMap.det L.toLinearMap) := by
  let b := Module.finBasis ℂ D
  have hc (i j) : Differentiable ℂ (fun L : D →L[ℂ] D => b.repr (L (b j)) i) :=
    (b.coord i).toContinuousLinearMap.differentiable.comp
      (ContinuousLinearMap.apply ℂ D (b j)).differentiable
  simp only [← LinearMap.det_toMatrix b, Matrix.det_apply', LinearMap.toMatrix_apply,
    ContinuousLinearMap.coe_coe]
  fun_prop

def jac (g : D → D) (z : D) := LinearMap.det (fderiv ℂ g z).toLinearMap

theorem jac_analytic {g : D → D} {z : D} (hg : AnalyticAt ℂ g z) :
    AnalyticAt ℂ (jac g) z := by
  let _ := FiniteDimensional.completeSpace ℂ D
  have hd := MultiComplexRegularity.differentiableOn_analyticOnNhd isOpen_univ
    (det_differentiable (D := D)).differentiableOn
  exact (hd _ (mem_univ _)).comp hg.fderiv

variable (e : B ≃L[ℂ] D)

omit [FiniteDimensional ℂ B] in
include hp in
theorem jac_zero (a : T) (c : S) {z : D} (hz : z ∈ domain D B p a c) :
    jac (e ∘ expression D B p a c) z = 0 ↔ (chartAt D a).symm z ∈ ramification D B p := by
  let g := e ∘ expression D B p a c
  have h : Function.Bijective (fderiv ℂ g z) ↔ (chartAt D a).symm z ∉ ramification D B p := by
    unfold g
    rw [fderiv_comp z e.differentiableAt (expression_hol hp a c hz),e.fderiv]
    exact (Function.Bijective.of_comp_iff' e.bijective _).trans (expression_regular hp a c hz)
  change LinearMap.det (fderiv ℂ g z).toLinearMap = 0 ↔ _
  rw [LinearMap.det_eq_zero_iff_ker_ne_bot,ne_eq,LinearMap.ker_eq_bot]
  have h' : Function.Injective (fderiv ℂ g z).toLinearMap ↔ Function.Bijective (fderiv ℂ g z) :=
    ⟨fun hi => ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩,fun hi => hi.1⟩
  rw [h',h,not_not]

include hp in
theorem ramification_analytic (dim : Module.finrank ℂ D = Module.finrank ℂ B) :
    LocallyPrincipal D (ramification D B p) := by
  let e := ContinuousLinearEquiv.ofFinrankEq dim.symm
  intro x
  let a := chartAt D x
  let c := chartAt B (p x)
  have hx : x ∈ a.source := mem_chart_source _ _
  have hz : a x ∈ domain D B p x (p x) := by
    refine ⟨a.map_source hx,?_⟩
    change p (a.symm (a x)) ∈ c.source
    rw [a.left_inv hx]
    exact mem_chart_source _ _
  refine ⟨jac (e ∘ expression D B p x (p x)),jac_analytic
    ((e.toContinuousLinearMap.analyticAt _).comp (expression_analytic hp x (p x) _ hz)),?_⟩
  filter_upwards [a.open_source.mem_nhds hx, (a.continuousAt hx).eventually
    ((domain_open hp x (p x)).eventually_mem hz)] with y hy hy'
  have h := jac_zero hp e x (p x) hy'
  rw [show (chartAt D x).symm (a y) = y from a.left_inv hy] at h
  exact h.symm

omit [FiniteDimensional ℂ D] [IsManifold I₁ 1 T] in
theorem LocallyPrincipal.closed {R : Set T} (h : LocallyPrincipal D R) :
    IsClosed R := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨g,hg,he⟩ := h x
  have hn : g (chartAt D x x) ≠ 0 := mt he.self_of_nhds.mpr hx
  have hc := hg.continuousAt.comp ((chartAt D x).continuousAt (mem_chart_source _ _))
  filter_upwards [he,hc.eventually_ne hn] with y hy hne
  exact mt hy.mp hne

end NonlinearBKNMorphism.Subfibrations.CompactBranch
