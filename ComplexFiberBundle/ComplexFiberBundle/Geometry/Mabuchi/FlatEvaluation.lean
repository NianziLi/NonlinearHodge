import ComplexFiberBundle.Geometry.FlatBundles.FlatBundleIsomorphism
import ComplexFiberBundle.Geometry.Suspension.SuspensionMaps
import ComplexFiberBundle.Geometry.ChernConnections.EqualityOfInducedConnections

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.Suspension
open NzLean.NonlinearHarmonicMetrics.Lemma511
open NzLean.RelativelyKahlerFibrations.Lemma426

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

/-- The orbit equation for the evaluation of a flat principal frame. -/
theorem evaluate_orbits {Γ D H Y : Type} [Group Γ] [Group H]
    [MulAction Γ D] [MulAction H Y] (ρ : Γ →* H)
    (p : PrincipalTotal D ρ) (y : Y) (p' : PrincipalTotal D ρ) (y' : Y) :
    evaluateP ρ p y = evaluateP ρ p' y' ↔
      ∃ g : H, p' = moveP ρ p g ∧ y = g • y' := by
  constructor
  · intro h
    have he : aRep ρ p y = aRep ρ p' y' := (bundleEquiv ρ).injective h
    exact Quotient.exact he
  · rintro ⟨g,rfl,rfl⟩
    exact (evaluateP_move ρ p g y').symm

theorem flat_real_at {E F M N : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
    {f : M → N} {x : M}
    (h : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ f x) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f x := by
  rw [← contMDiffWithinAt_univ, contMDiffWithinAt_iff] at h ⊢
  exact ⟨h.1,h.2.restrict_scalars ℝ⟩

variable (S H Y : ComplexManifold.{0}) [Group H.carrier] [MulAction H.carrier Y.carrier]
  {Γ D : Type} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
  [TopologicalSpace D] [MulAction Γ D]
  (ρ : Γ →* H.carrier) (π : D → S.carrier)
  (inv : ∀ γ : Γ, ∀ d, π (γ • d) = π d) (hp : Continuous π)
  (A : DeckAtlas π inv)
  (hol : MDifferentiable ((𝓘(ℂ,H.model)).prod (𝓘(ℂ,Y.model))) 𝓘(ℂ,Y.model)
    (fun z : H.carrier × Y.carrier => z.1 • z.2))

include hol in
theorem action_contMDiff :
    ContMDiff ((𝓘(ℂ,H.model)).prod (𝓘(ℂ,Y.model))) 𝓘(ℂ,Y.model) ∞
      (fun z : H.carrier × Y.carrier => z.1 • z.2) := by
  have prodReg : IsManifold ((𝓘(ℂ,H.model)).prod (𝓘(ℂ,Y.model))) ⊤
      (H.carrier × Y.carrier) := inferInstance
  let : ChartedSpace (H.model × Y.model) (H.carrier × Y.carrier) :=
    prodChartedSpace H.model H.carrier Y.model Y.carrier
  let M : ComplexManifold.{0} :=
    { carrier := H.carrier × Y.carrier
      model := H.model × Y.model
      charted := prodChartedSpace H.model H.carrier Y.model Y.carrier
      smoothAtlas := by rw [modelWithCornersSelf_prod]; exact prodReg }
  let F : ComplexManifold.HolomorphicMap M Y :=
    ⟨fun z : H.carrier × Y.carrier => z.1 • z.2, by
      change MDifferentiable 𝓘(ℂ,H.model × Y.model) 𝓘(ℂ,Y.model)
        (fun z : H.carrier × Y.carrier => z.1 • z.2)
      rw [modelWithCornersSelf_prod]
      exact hol⟩
  rw [← modelWithCornersSelf_prod]
  exact F.contMDiff_infty

section Regularity
variable [Nonempty Y.carrier] [MulAction Γ H.carrier] [MulAction Γ Y.carrier]
  [ContinuousConstSMul Γ H.carrier] [ContinuousConstSMul Γ Y.carrier]
  (eqv : ∀ γ : Γ, ∀ g : H.carrier, ∀ y : Y.carrier, (γ • g) • y = γ • (g • y))

local notation "P₁" => Total Γ D H.carrier
local notation "X₁" => Total Γ D Y.carrier
local notation "IP" => ModelWithCorners.prod (𝓘(ℂ,S.model)) (𝓘(ℂ,H.model))
local notation "IX" => ModelWithCorners.prod (𝓘(ℂ,S.model)) (𝓘(ℂ,Y.model))
local notation "IY" => 𝓘(ℂ,Y.model)
local notation "ev" => (fun z : P₁ × Y.carrier =>
  mapFiber (fun g : H.carrier => g • Prod.snd z) (fun γ g => eqv γ g (Prod.snd z)) (Prod.fst z))
include hol in
/-- Joint evaluation of a quotient frame and a point of the fiber in
the native complex suspension atlases. -/
theorem flat_evaluation_regular :
    letI : ChartedSpace (S.model × H.model) P₁ := A.complexChartedSpace π inv hp
    letI : ChartedSpace (S.model × Y.model) X₁ := A.complexChartedSpace π inv hp
    ContMDiff ((𝓘(ℂ,S.model × H.model)).prod IY) 𝓘(ℂ,S.model × Y.model) ∞ ev := by
  let : ChartedSpace (S.model × H.model) P₁ := A.complexChartedSpace π inv hp
  let : ChartedSpace (S.model × Y.model) X₁ := A.complexChartedSpace π inv hp
  rw [modelWithCornersSelf_prod,modelWithCornersSelf_prod]
  let : ChartedSpace (ModelProd S.model H.model) P₁ := A.complexChartedSpace π inv hp
  let : ChartedSpace (ModelProd S.model Y.model) X₁ := A.complexChartedSpace π inv hp
  intro x
  let s := project π inv x.1
  let u := trivialization (Y := H.carrier) π inv (A.chart s) hp (A.domain s).isOpen ⟨s,A.mem s⟩
  let v := trivialization (Y := Y.carrier) π inv (A.chart s) hp (A.domain s).isOpen ⟨s,A.mem s⟩
  have hs : x.1 ∈ u.source := u.mem_source.mpr (A.mem s)
  have hπ (z : P₁ × Y.carrier) : project π inv (ev z) = project π inv z.1 :=
    project_mapFiber π inv _ _ _
  have he (z : P₁ × Y.carrier) (hz : z.1 ∈ u.source) :
      v (ev z) = ((u z.1).1,(u z.1).2 • z.2) :=
    trivialization_mapFiber π inv hp (fun g : H.carrier => g • z.2)
      (fun γ g => eqv γ g z.2) (A.chart s) ⟨s,A.mem s⟩ z.1 (u.mem_source.mp hz)
  have hu : ContMDiffAt IP IP ∞ u x.1 :=
    (A.contMDiffAt_productChart (B := S.model) (V := H.model) π inv hp x.1).of_le le_top
  have hv := (A.contMDiffAt_productChart_symm (B := S.model) (V := Y.model)
    π inv hp (ev x)).of_le (show (∞ : WithTop ℕ∞) ≤ ⊤ from le_top)
  rw [hπ x] at hv
  change ContMDiffAt IX IX ∞ v.toOpenPartialHomeomorph.symm (v (ev x)) at hv
  rw [he x hs] at hv
  have hu' : ContMDiffAt (ModelWithCorners.prod IP IY) IP ∞ (fun z : P₁ × Y.carrier => u z.1) x :=
    hu.comp x contMDiffAt_fst
  have ha := action_contMDiff H Y hol
  have hd : ContMDiffAt (ModelWithCorners.prod IP IY) IX ∞
      (fun z : P₁ × Y.carrier => ((u z.1).1,(u z.1).2 • z.2)) x :=
    hu'.fst.prodMk ((ha _).comp x (hu'.snd.prodMk contMDiffAt_snd))
  apply (hv.comp x hd).congr_of_eventuallyEq
  filter_upwards [(u.open_source.preimage continuous_fst).mem_nhds hs] with z hz
  change ev z = v.toOpenPartialHomeomorph.symm ((u z.1).1,(u z.1).2 • z.2)
  rw [← he z hz]
  apply (v.toOpenPartialHomeomorph.left_inv _).symm
  apply v.mem_source.mpr
  rw [hπ z]
  exact u.mem_source.mp hz


/-- In a deck chart, the local representative has principal group
coordinate one and fiber coordinate the second coordinate of the chart. -/
theorem flat_evaluation_sections :
    letI : ChartedSpace (S.model × H.model) P₁ := A.complexChartedSpace π inv hp
    letI : ChartedSpace (S.model × Y.model) X₁ := A.complexChartedSpace π inv hp
    ∀ x : X₁, ∃ (p : X₁ → P₁) (y : X₁ → Y.carrier),
      ContMDiffAt 𝓘(ℝ,S.model × Y.model) 𝓘(ℝ,S.model × H.model) ∞ p x ∧
      ContMDiffAt 𝓘(ℝ,S.model × Y.model) 𝓘(ℝ,Y.model) ∞ y x ∧
      ∀ᶠ z in 𝓝 x, ev (p z,y z) = z := by
  let : ChartedSpace (S.model × H.model) P₁ := A.complexChartedSpace π inv hp
  let : ChartedSpace (S.model × Y.model) X₁ := A.complexChartedSpace π inv hp
  let : ChartedSpace (ModelProd S.model H.model) P₁ := A.complexChartedSpace π inv hp
  let : ChartedSpace (ModelProd S.model Y.model) X₁ := A.complexChartedSpace π inv hp
  intro x
  let s := project π inv x
  let u := trivialization (Y := H.carrier) π inv (A.chart s) hp (A.domain s).isOpen ⟨s,A.mem s⟩
  let v := trivialization (Y := Y.carrier) π inv (A.chart s) hp (A.domain s).isOpen ⟨s,A.mem s⟩
  let p : X₁ → P₁ := fun z => u.toOpenPartialHomeomorph.symm ((v z).1,1)
  have hs : x ∈ v.source := v.mem_source.mpr (A.mem s)
  have ht (z : X₁) (hz : z ∈ v.source) : ((v z).1,(1 : H.carrier)) ∈ u.target := by
    apply u.mem_target.mpr
    change (v.toOpenPartialHomeomorph z).1 ∈ u.baseSet
    rw [v.proj_toFun z hz]
    exact v.mem_source.mp hz
  have he (z : X₁) (hz : z ∈ v.source) : u (p z) = ((v z).1,1) :=
    u.toOpenPartialHomeomorph.right_inv (ht z hz)
  have hsrc (z : X₁) (hz : z ∈ v.source) : p z ∈ u.source :=
    u.toOpenPartialHomeomorph.map_target (ht z hz)
  have hπ : project π inv (p x) = s := by
    exact ((u.proj_toFun (p x) (hsrc x hs)).symm.trans
      (congrArg Prod.fst (he x hs))).trans (v.proj_toFun x hs)
  refine ⟨p,fun z => (v z).2,flat_real_at ?_,flat_real_at ?_,?_⟩
  · rw [modelWithCornersSelf_prod,modelWithCornersSelf_prod]
    have hv : ContMDiffAt IX IX ∞ v x :=
      (A.contMDiffAt_productChart (B := S.model) (V := Y.model) π inv hp x).of_le le_top
    have hu := (A.contMDiffAt_productChart_symm (B := S.model) (V := H.model)
      π inv hp (p x)).of_le (show (∞ : WithTop ℕ∞) ≤ ⊤ from le_top)
    rw [hπ] at hu
    change ContMDiffAt IP IP ∞ u.toOpenPartialHomeomorph.symm (u (p x)) at hu
    rw [he x hs] at hu
    exact hu.comp x (hv.fst.prodMk contMDiffAt_const)
  · rw [modelWithCornersSelf_prod]
    have hv : ContMDiffAt IX IX ∞ v x :=
      (A.contMDiffAt_productChart (B := S.model) (V := Y.model) π inv hp x).of_le le_top
    exact hv.snd
  · filter_upwards [v.open_source.mem_nhds hs] with z hz
    let g := fun h : H.carrier => h • (v z).2
    have hg : ∀ γ : Γ, ∀ h, g (γ • h) = γ • g h := fun γ h => eqv γ h _
    change mapFiber g hg (p z) = z
    apply v.toOpenPartialHomeomorph.injOn _ hz
    · have hh : v (mapFiber g hg (p z)) = Prod.map id g (u (p z)) :=
        trivialization_mapFiber π inv hp g hg (A.chart s) ⟨s,A.mem s⟩ (p z)
          (u.mem_source.mp (hsrc z hz))
      change v (mapFiber g hg (p z)) = v z
      rw [hh,he z hz]
      exact Prod.ext rfl (one_smul H.carrier (v z).2)
    · apply v.mem_source.mpr
      rw [project_mapFiber]
      exact u.mem_source.mp (hsrc z hz)

end Regularity

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
