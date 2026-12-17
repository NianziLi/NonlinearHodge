import ComplexFiberBundle.Geometry.Mabuchi.FlatEvaluation
import ComplexFiberBundle.Geometry.Mabuchi.FlatPrincipalAtlas
import ComplexFiberBundle.Analysis.ComplexAnalysis.MultiComplexAnalytic

import ComplexFiberBundle.Geometry.FlatBundles.FlatFrameSmoothnessCriterion

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.Suspension
open NzLean.NonlinearHarmonicMetrics.Lemma511
open NzLean.NonlinearHarmonicMetrics.FlatFrameSmoothnessCriterion (Sheet)
open NzLean.RelativelyKahlerFibrations.Lemma426

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable (S H Y : ComplexManifold.{0}) [Group H.carrier]
  [IsTopologicalGroup H.carrier] [LieGroup 𝓘(ℂ,H.model) ⊤ H.carrier]
  [Nonempty Y.carrier] [MulAction H.carrier Y.carrier]
  {Γ D : Type} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
  [TopologicalSpace D] [MulAction Γ D]
  (ρ : Γ →* H.carrier) (π : D → S.carrier)
  (inv : ∀ γ : Γ, ∀ d, π (γ • d) = π d) (hp : Continuous π)
  (A : DeckAtlas π inv)
  (hol : MDifferentiable ((𝓘(ℂ,H.model)).prod (𝓘(ℂ,Y.model))) 𝓘(ℂ,Y.model)
    (fun z : H.carrier × Y.carrier => z.1 • z.2))

include hol in
omit [IsTopologicalGroup H.carrier] [LieGroup 𝓘(ℂ,H.model) ⊤ H.carrier]
    [Nonempty Y.carrier] in
theorem flat_action_analytic (g : H.carrier) :
    ContMDiff 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) ⊤ (fun y : Y.carrier => g • y) := by
  let F : ComplexManifold.HolomorphicMap Y Y :=
    ⟨fun y => g • y,hol.comp (mdifferentiable_const.prodMk mdifferentiable_id)⟩
  let := NormedSpace.restrictScalars ℝ ℂ Y.model
  apply F.contMDiff_of_open_regularity
  intro W f ho hd
  exact (MultiComplexRegularity.differentiableOn_analyticOnNhd ho hd).contDiffOn ho.uniqueDiffOn

/-- The complex suspension with the action restricted along the given
monodromy representation. -/
abbrev flatAssociated : ComplexManifold.{0} := by
  letI : MulAction Γ Y.carrier := MulAction.compHom Y.carrier ρ
  letI : ContinuousConstSMul Γ Y.carrier :=
    ⟨fun g => (flat_action_analytic H Y hol (ρ g)).continuous⟩
  exact A.complexManifold (M := S) (N := Y) π inv hp
    (fun g => flat_action_analytic H Y hol (ρ g))

local notation "P₀" => flatPrincipal S H ρ π inv hp A
local notation "X₀" => flatAssociated S H Y ρ π inv hp A hol

/-- The flat diagonal quotient is the holomorphic associated quotient
of the actual principal suspension. Its map on representatives is
`([d,g],y) ↦ [d,g • y]`. -/
def flatAssociatedOfAtlas
    (B : PrincipalAtlas ℂ S.model H.model (P₀).model S.carrier H.carrier (P₀).carrier)
    (hproj : B.proj = pProj ρ π inv)
    (hact : B.act = fun z => moveP ρ z.1 z.2) :
    AssociatedQuotient B Y.model (X₀).model Y.carrier (X₀).carrier := by
  letI : MulAction Γ H.carrier := MulAction.compHom H.carrier ρ
  letI : ContinuousConstSMul Γ H.carrier := ⟨fun _ => continuous_const.mul continuous_id⟩
  letI : MulAction Γ Y.carrier := MulAction.compHom Y.carrier ρ
  letI : ContinuousConstSMul Γ Y.carrier :=
    ⟨fun g => (flat_action_analytic H Y hol (ρ g)).continuous⟩
  have eqv : ∀ γ : Γ, ∀ g : H.carrier, ∀ y : Y.carrier, (γ • g) • y = γ • (g • y) :=
    fun γ g y => mul_smul (ρ γ) g y
  let : ChartedSpace (S.model × H.model) (Total Γ D H.carrier) := A.complexChartedSpace π inv hp
  let : ChartedSpace (S.model × Y.model) (Total Γ D Y.carrier) := A.complexChartedSpace π inv hp
  have hq : ContMDiff ((𝓘(ℂ,S.model × H.model)).prod (𝓘(ℂ,Y.model)))
      𝓘(ℂ,S.model × Y.model) ∞
      (fun z : Total Γ D H.carrier × Y.carrier => evaluateP ρ z.1 z.2) :=
    flat_evaluation_regular S H Y π inv hp A hol eqv
  refine ⟨hol,xProj ρ π inv,fun z => evaluateP ρ z.1 z.2,?_,hq.mdifferentiable (by simp),
    ?_,?_,?_,?_⟩
  · exact (A.holomorphicProjection (M := S) (N := Y) π inv hp
      (fun g => flat_action_analytic H Y hol (ρ g))).holomorphic
  · change ContMDiff ((𝓘(ℝ,S.model × H.model)).prod (𝓘(ℝ,Y.model)))
      𝓘(ℝ,S.model × Y.model) ∞
      (fun z : Total Γ D H.carrier × Y.carrier => evaluateP ρ z.1 z.2)
    rw [← modelWithCornersSelf_prod] at hq ⊢
    let : ChartedSpace ((S.model × H.model) × Y.model) (Total Γ D H.carrier × Y.carrier) :=
      prodChartedSpace (S.model × H.model) (Total Γ D H.carrier) Y.model Y.carrier
    exact fun x => flat_real_at (hq x)
  · intro p y
    rw [hproj]
    exact Quotient.inductionOn p (fun _ => rfl)
  · intro p y p' y'
    rw [hact]
    exact evaluate_orbits ρ p y p' y'
  · exact flat_evaluation_sections S H Y π inv hp A eqv

include A in
omit [DiscreteTopology Γ] in
/-- A sheet with domain containing each chosen point, supplied by a
deck chart. The map is totalized using the chart center. -/
theorem deck_sheet (x : S.carrier) :
    ∃ U τ, x ∈ U ∧ Sheet π U τ := by
  classical
  let τ : S.carrier → D := fun z =>
    if hz : z ∈ A.domain x then A.unitPoint x z hz else A.unitPoint x x (A.mem x)
  have he (z : S.carrier) (hz : z ∈ A.domain x) : τ z = A.unitPoint x z hz :=
    dite_eq_left hz
  have ht : ContinuousOn τ (A.domain x) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hm : Continuous (fun z : A.domain x => ((A.chart x).product.symm (z,1)).val) :=
      continuous_subtype_val.comp ((A.chart x).product.symm.continuous.comp
        (continuous_id.prodMk continuous_const))
    refine hm.congr fun z => ?_
    exact (he z.val z.property).symm
  refine ⟨A.domain x,τ,A.mem x,(A.domain x).isOpen,?_⟩
  intro z hz
  exact ⟨ht.continuousAt ((A.domain x).isOpen.mem_nhds hz),
    (congrArg π (he z hz)).trans (A.unitPoint_base x z hz)⟩

/-- The associated quotient with the canonical principal atlas. -/
def flatAssociatedQuotient :
    AssociatedQuotient (flatPrincipalAtlas S H ρ π inv hp A)
      Y.model (X₀).model Y.carrier (X₀).carrier :=
  flatAssociatedOfAtlas S H Y ρ π inv hp A hol (flatPrincipalAtlas S H ρ π inv hp A) rfl rfl

/-- Principal and associated atlases with their simultaneous quotient
formulas and local flat holomorphic frames. -/
theorem flatPrincipalAndAssociated :
    ∃ (P : PrincipalAtlas ℂ S.model H.model (P₀).model S.carrier H.carrier (P₀).carrier)
        (Q : AssociatedQuotient P Y.model (X₀).model Y.carrier (X₀).carrier),
      P.proj = pProj ρ π inv ∧
      (∀ p g, P.act (p,g) = moveP ρ p g) ∧
      Q.f = xProj ρ π inv ∧
      (∀ p y, Q.q (p,y) = evaluateP ρ p y) ∧
      ∀ x : S.carrier, ∃ U τ, x ∈ U ∧ Sheet π U τ ∧
        ∀ s ∈ U, P.proj (pRep ρ (τ s) 1) = s ∧
          ContMDiffAt (M' := (P₀).carrier) 𝓘(ℂ,S.model) 𝓘(ℂ,(P₀).model) ∞
            (fun z : S.carrier => pRep ρ (τ z) 1) s := by
  refine ⟨flatPrincipalAtlas S H ρ π inv hp A,flatAssociatedQuotient S H Y ρ π inv hp A hol,
    rfl,fun _ _ => rfl,rfl,fun _ _ => rfl,?_⟩
  intro x
  obtain ⟨U,τ,hx,hτ⟩ := deck_sheet S π inv A x
  refine ⟨U,τ,hx,hτ,?_⟩
  intro s hs
  exact ⟨(hτ.2 s hs).2,flatPrincipal_section S H ρ π inv hp A U τ hτ.1
    (fun z hz => (hτ.2 z hz).1.continuousWithinAt) (fun z hz => (hτ.2 z hz).2) s hs⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
