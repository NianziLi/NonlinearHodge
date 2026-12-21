import NonlinearBKNMorphism.Geometry.Subfibrations.ProductSmooth
import NonlinearBKNMorphism.Geometry.Products.TangentAtlas
import NonlinearBKNMorphism.Geometry.Correspondence.FormContinuity

/-! # Smooth local trivializations of the fiber product -/

open scoped Manifold ContDiff Topology
open Filter
open NonlinearBKNMorphism.Subfibrations
open NonlinearBKNMorphism.Graphs.ComplexCoordinates
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42
open NonlinearBKNMorphism.Graphs

namespace NonlinearBKNMorphism.Products

noncomputable section

universe u v v' w z z'

variable {B V W : Type u} {X : Type v} {Z : Type v'} {S : Type w}
  {Y : Type z} {U : Type z'}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
  [ChartedSpace (B × W) Z] [IsManifold 𝓘(ℝ, B × W) ∞ Z]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  [TopologicalSpace U] [T2Space U] [SecondCountableTopology U]
  [ChartedSpace W U] [IsManifold 𝓘(ℝ, W) ∞ U]
  (P : ComplexFiberBundleOver B V X S Y)
  (Q : ComplexFiberBundleOver B W Z S U)

local notation "D" => B × V × W
local notation "ID" => 𝓘(ℝ,B × V × W)
local notation "IS" => 𝓘(ℝ,B)
local notation "IY" => 𝓘(ℝ,V)
local notation "IU" => 𝓘(ℝ,W)

open Set

local instance productFiberCharts : ChartedSpace (V × W) (Y × U) := prodChartedSpace V Y W U

local instance productBaseSmooth : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

/-- Intersect any two smooth bundle trivializations, retaining the full
product as typical fiber. The inverse is smooth into the submanifold. -/
theorem smooth_trivialization (s : S) :
    letI := fiberAtlas (smoothPair P Q)
    ∃ (A : Set S) (e : OpenPartialHomeomorph (FiberProduct P Q) (S × Y × U)),
      s ∈ A ∧ SmoothTrivialization (B := B) (V := V × W) (projection P Q) A e := by
  let _ := fiberAtlas (smoothPair P Q)
  have hyu : IsManifold 𝓘(ℝ,V × W) ∞ (Y × U) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod Y U
  obtain ⟨A,a,hs,ha⟩ := P.locallyTrivial s
  obtain ⟨C,b,hc,hb⟩ := Q.locallyTrivial s
  obtain ⟨t,ht⟩ := projection_surjective P Q s
  have h₁ : t.val.1 ∈ a.source := by rw [ha.source_eq]; exact show projection P Q t ∈ A from ht.symm ▸ hs
  have h₂ : t.val.2 ∈ b.source := by
    rw [hb.source_eq,mem_preimage,← t.property]
    exact show projection P Q t ∈ C from ht.symm ▸ hc
  let c : Adapted S Y U t :=
    { base := OpenPartialHomeomorph.refl S
      a := a
      b := b
      ha := h₁
      hb := h₂
      left := fun x hx => ⟨mem_univ _,ha.over_base x hx⟩
      right := fun x hx => ⟨mem_univ _,hb.over_base x hx⟩ }
  have f := product_smooth P Q
  obtain ⟨af,ai⟩ := Cartesian.trivialization_smooth ha
  obtain ⟨bf,bi⟩ := Cartesian.trivialization_smooth hb
  refine ⟨A ∩ C,c.chart,⟨hs,hc⟩,?_⟩
  apply Cartesian.trivialization_of_smooth (ha.open_base.inter hb.open_base)
  · ext z
    change z.val.1 ∈ a.source ∧ z.val.2 ∈ b.source ↔ P.f z.val.1 ∈ A ∩ C
    rw [ha.source_eq,hb.source_eq,mem_preimage,mem_preimage,← z.property]
    rfl
  · ext r
    change (r.1,r.2.1) ∈ a.target ∧ (r.1,r.2.2) ∈ b.target ↔ _
    rw [ha.target_eq,hb.target_eq]
    simp only [mem_prod,mem_univ,and_true,mem_inter_iff]
  · intro z hz
    exact ha.over_base _ hz.1
  · intro z hz
    have da := (af.contMDiffAt (a.open_source.mem_nhds hz.1)).comp z (f.left z)
    have db := (bf.contMDiffAt (b.open_source.mem_nhds hz.2)).comp z (f.right z)
    have h := da.fst.prodMk (da.snd.prodMk db.snd)
    rw [← modelWithCornersSelf_prod] at h
    exact h.contMDiffWithinAt
  · intro r hr
    apply ContMDiffAt.contMDiffWithinAt
    have d : ContMDiffAt ((IS).prod ((IY).prod IU)) ((IS).prod ((IY).prod IU)) ∞ id r :=
      contMDiffAt_id
    have da := (ai.contMDiffAt (a.open_target.mem_nhds hr.1)).comp r (d.fst.prodMk d.snd.fst)
    have db := (bi.contMDiffAt (b.open_target.mem_nhds hr.2)).comp r (d.fst.prodMk d.snd.snd)
    have h : (Subtype.val ∘ c.chart.symm) =ᶠ[𝓝 r]
        (fun z => (a.symm (z.1,z.2.1), b.symm (z.1,z.2.2))) := by
      filter_upwards [c.chart.open_target.eventually_mem hr] with z hz
      exact c.write_val z hz
    rw [modelWithCornersSelf_prod]
    apply f.mapAt
    · apply da.congr_of_eventuallyEq
      exact h.mono fun _ he => congrArg Prod.fst he
    · apply db.congr_of_eventuallyEq
      exact h.mono fun _ he => congrArg Prod.snd he

end
end NonlinearBKNMorphism.Products
