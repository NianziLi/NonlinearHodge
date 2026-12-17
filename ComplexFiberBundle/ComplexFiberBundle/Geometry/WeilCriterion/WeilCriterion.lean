import ComplexFiberBundle.Geometry.WeilCriterion.WeilPrincipalCriterion
import ComplexFiberBundle.Geometry.WeilCriterion.WeilAssociatedGeometry
import ComplexFiberBundle.Geometry.WeilCriterion.WeilAdjointModule
import ComplexFiberBundle.Geometry.WeilCriterion.WeilDeterminantDegree
import ComplexFiberBundle.Geometry.WeilCriterion.WeilTangentFrame
import ComplexFiberBundle.Geometry.WeilCriterion.WeilDiscRefinement

/-!
# The nonlinear Weil criterion

Use a finite disc atlas subordinate to the holomorphic principal charts.
The associated bundle is specified by genuine product trivializations in
the fiber coordinates. The degree-zero condition on each Remak summand
is vanishing of the determinant first Chern class over ℂ. The torsion
condition uses the oriented clutching class of the very same transitions.
-/

noncomputable section
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.Weil
open CoverDolbeault AdaptedFrames FlatCharts
open NzLean.Arithmetic.AssociatedTau
open NzLean.ComplexGeometry.HolomorphicTau
open ComplexFiberBundle.Algebra.LieAlgebras
open ComplexFiberBundle.Topology.Surfaces.DiskCuts.ImageFan
open ComplexFiberBundle.Topology.Surfaces.Clutching
namespace ComplexFiberBundle.Geometry.WeilCriterion

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
local notation "IC" => 𝓘(ℂ,ℂ)
local notation "IG(" G ")" => 𝓘(ℂ, ComplexManifold.model G)

local instance concreteTopology (G : ComplexManifold) [Group G.carrier]
    [LieGroup IG(G) ⊤ G.carrier] : IsTopologicalGroup G.carrier := groupTopology G

variable {G B Total : ComplexManifold} [Group G.carrier] [LieGroup IG(G) ⊤ G.carrier]
    [ChartedSpace ℂ B.carrier]
    {ι : Type}
    {O : ι → Opens B.carrier} {g : ι → ι → B.carrier → G.carrier}
    {J : ι → ι → B.carrier → ℂ →L[ℂ] ℂ}
    (F : GoodDiscs O J)
    (gHol : ∀ i j, MDifferentiableOn IC IG(G) (g i j) (O i ∩ O j))
    (cocycle : ∀ i j k s, s ∈ O i → s ∈ O j → s ∈ O k → g j k s * g i j s = g i k s)

/-- The adjoint bundle in the chosen charts, with no auxiliary representation. -/
def adjointBundle : Remak.Bundle O G.model where
  T i j s := PrincipalGeometry.adjointTangent G (g i j s)
  hol i j := by
    obtain ⟨ρ,hρ,h,_⟩ := CentralProduct.actualAdjoint G
    have h' : PrincipalGeometry.adjointTangent G = ⇑ρ := funext fun a => (hρ a).symm
    rw [h']
    exact h.comp_mdifferentiableOn (gHol i j)
  refl i s hi v := by
    obtain ⟨ρ,hρ,_⟩ := CentralProduct.actualAdjoint G
    have h : g i i s = 1 := mul_right_cancel ((cocycle i i i s hi hi hi).trans (one_mul _).symm)
    rw [← hρ, h, map_one]
    rfl
  cocycle i j k s hi hj hk v := by
    obtain ⟨ρ,hρ,_⟩ := CentralProduct.actualAdjoint G
    simp only [← hρ]
    change (ρ (g j k s) * ρ (g i j s)) v = _
    rw [←map_mul, cocycle i j k s hi hj hk]

variable [ConnectedSpace G.carrier] [Fintype ι]
    [CompactSpace B.carrier] [ConnectedSpace B.carrier] [T2Space B.carrier]
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [Module (MonoidAlgebra ℂ G.carrier) P] [IsScalarTower ℂ (MonoidAlgebra ℂ G.carrier) P]
    {shift : ι → ι → B.carrier → ℂ → P}
    (bundle : PrincipalGeometry Total B G) (frames : bundle.FormCoordinates O g J shift)
    (law : CurveShiftLaw bundle frames F.frames)
    {s : B.carrier} {m : ℕ} {M : Presentation s m}
    {v : (underlyingPrincipal F gHol cocycle).TotalSpace} {c : FundamentalGroup G.carrier 1}
    (hc : Characteristic (underlyingPrincipal F gHol cocycle) v M c)
    {I : Type} [Fintype I] {V : I → Type}
    [∀ a, NormedAddCommGroup (V a)] [∀ a, NormedSpace ℂ (V a)]
    [∀ a, FiniteDimensional ℂ (V a)] {factors : ∀ a, Remak.Bundle O (V a)}
    (split : Remak.Decomposition (adjointBundle gHol cocycle) factors)
    {Y : ComplexManifold} [MulAction G.carrier Y.carrier]
    {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E X] {f : X → B.carrier} {U : OpenCover X (ι × Y.carrier)}
    {k : Atlas (E := E) (B := ℂ) f U Y.model}
    (D : Associated.ProductAtlas k F.frames g) (A : Associated.Joint G Y)

include law hc split D A in
/-- Corollary 3.24. Every holomorphic connection on the associated bundle
is flat. Degree zero for the indecomposable adjoint summands and torsion
of the clutching class imply existence. For finite-dimensional holomorphic
vector fields and a faithful action these conditions are also necessary. -/
theorem weilCriterion_in_charts (red : IsReductiveComplexGroup G)
    (ind : ∀ a, Remak.Indecomposable (factors a)) :
    let numerical := (∀ a, F.DetChernZero (factors a)) ∧ IsOfFinOrder c
    (∀ σ : k.HolomorphicLift, FlatInCharts σ) ∧
    (numerical → k.holomorphicSequence.HasGlobalSplitting ∧ ∃ σ : k.HolomorphicLift, FlatInCharts σ) ∧
    (∀ [FiniteDimensional ℂ (H0 Y)] [FaithfulSMul G.carrier Y.carrier],
      k.holomorphicSequence.HasGlobalSplitting ↔ numerical) := by
  have principal := principal_criterion F gHol cocycle bundle frames law
    (adjointBundle gHol cocycle) (fun _ _ _ _ _ => rfl) hc red
  have numerical := principal.trans (and_congr
    ((split.nonempty_iff (e := F.frames)).trans
      (forall_congr' fun a => F.atiyah_weil_discs (factors a) (ind a))) Iff.rfl)
  obtain ⟨automatic,forward,backward⟩ := D.principalAssociated bundle frames gHol law A red
  exact ⟨automatic,fun h => forward (numerical.mpr h),backward.trans numerical⟩

include law hc split D A in
/-- Necessity on any prescribed direct-sum decomposition, without an
indecomposability requirement. -/
theorem weilCriterion_necessary (red : IsReductiveComplexGroup G)
    [FiniteDimensional ℂ (H0 Y)] [FaithfulSMul G.carrier Y.carrier]
    (h : k.holomorphicSequence.HasGlobalSplitting) :
    (∀ a, F.DetChernZero (factors a)) ∧ IsOfFinOrder c := by
  have forms := D.forms_of_splitting bundle frames gHol law A red h
  obtain ⟨⟨b⟩,ht⟩ := (principal_criterion F gHol cocycle bundle frames law
    (adjointBundle gHol cocycle) (fun _ _ _ _ _ => rfl) hc red).mp forms
  exact ⟨fun a => (F.trace_criterion (factors a)).mp
    (Remak.trace_exact_of_forms F.frames _ (split.restrict b a)),ht⟩

section Refined
variable (P₀ : PrincipalGeometry Total B G) (R : P₀.Refinement O)
    (a : MDifferentiable IC IG(B) (id : B.carrier → B.carrier))
    (b : MDifferentiable IG(B) IC (id : B.carrier → B.carrier))
    (D₀ : Associated.ProductAtlas k F.frames R.transition)

include a b D₀ A in
/-- Corollary 3.24 on the given principal bundle, written in compatible
coordinate discs. Such discs and the refinement are supplied by
PrincipalGeometry.refineCompactCurve. The proof constructs the principal
connection coordinates by differentiation. Both integers and the principal
clutching element are measured on the same positive surface polygon. -/
theorem weilCriterion [IsManifold IC ⊤ B.carrier]
    (red : IsReductiveComplexGroup G)
    (dec : Remak.Decomposition (adjointBundle (R.hol_scalar a) R.cocycle) factors)
    (ind : ∀ i, Remak.Indecomposable (factors i))
    (s₀ : B.carrier) :
    let X₀ := underlyingPrincipal F (R.hol_scalar a) R.cocycle
    (∀ σ : k.HolomorphicLift, FlatInCharts σ) ∧
    (∃ (m : ℕ) (M : Presentation s₀ m),
      ∀ v : X₀.TotalSpace, v.1 = s₀ → ∃ c, Characteristic X₀ v M c) ∧
    (∀ {m : ℕ} (M : Presentation s₀ m) (v : X₀.TotalSpace) (c : FundamentalGroup G.carrier 1),
      Characteristic X₀ v M c →
      let numerical := (∀ i, F.clutchingDegree M (factors i) = 0) ∧ IsOfFinOrder c
      (numerical → k.holomorphicSequence.HasGlobalSplitting ∧ ∃ σ : k.HolomorphicLift, FlatInCharts σ) ∧
      (∀ [FiniteDimensional ℂ (H0 Y)] [FaithfulSMul G.carrier Y.carrier],
        k.holomorphicSequence.HasGlobalSplitting ↔ numerical)) := by
  let _ := adjointModule G
  let _ := adjointTower G
  let C := R.formCoordinates F.frames a b (adjoint_action G)
  have hC : CurveShiftLaw R.bundle C F.frames := R.shiftLaw F.frames a b (adjoint_action G)
  have all := D₀.principalAssociated R.bundle C (R.hol_scalar a) hC A red
  refine ⟨all.1,clutching_exists F (R.hol_scalar a) R.cocycle s₀,?_⟩
  intro m M v c hv
  have h := weilCriterion_in_charts F (R.hol_scalar a) R.cocycle R.bundle C hC hv dec D₀ A red ind
  have eq := propext (forall_congr' fun i => F.detChernZero_iff_degree M (factors i))
  dsimp only at h ⊢
  rw [←eq]
  exact h.2
end Refined

end ComplexFiberBundle.Geometry.WeilCriterion
end
