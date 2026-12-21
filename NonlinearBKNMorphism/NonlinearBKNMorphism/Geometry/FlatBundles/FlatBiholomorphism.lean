import NonlinearBKNMorphism.Geometry.FlatBundles.FlatOriginalFibration
import NonlinearBKNMorphism.Geometry.Suspension.SuspensionLocalIso
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.HolomorphicMapSmooth
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.MultiComplexAnalytic

/-! # Suspension reconstruction of the original holomorphic fibration -/

noncomputable section
open Set CategoryTheory Filter Topology
open scoped Manifold Topology

namespace NonlinearHodge.PaperGeometry.FlatCharts.HorizontalProducts

open Suspension
universe u
variable {X B Y : ComplexManifold.{u}} {f : X.carrier → B.carrier} {ι : Type u}
  {split : ∀ x, TangentSequence.HorizontalLift (E := X.model) (B := B.model) f x}
  (A : HorizontalProducts X B Y f split ι)

variable {E Γ : Type u} [TopologicalSpace E] [Group Γ] [MulAction Γ E]
  [ContinuousConstSMul Γ E] {p : E → B.carrier} (cover : IsCoveringMap p)
  (invariant : ∀ g : Γ, ∀ z : E, p (g • z) = p z)
  (frame : (s : B.carrier) → CoverFiber p s)
  (free : ∀ s (g : Γ), g • (frame s).val = (frame s).val → g = 1)
  (transitive : ∀ s (b : CoverFiber p s), ∃ g : Γ, g • (frame s).val = b.val)
  [Nonempty B.carrier] [SimplyConnectedSpace E]

local notation "R" => atlasRepresentation Y A.core A.flat A.fiberHolomorphic cover invariant frame free transitive
local instance : MulAction Γ (R).V.carrier := actionOnPoints R
local notation "rec" => geometricReconstruction Y A.core A.flat A.fiberHolomorphic cover invariant frame free transitive


set_option quotPrecheck false
set_option maxHeartbeats 700000
local notation "Φ" => originalReconstruction A cover invariant frame free transitive
local notation "T" => Total Γ E (R).V.carrier
local notation "P" => ModelWithCorners.prod 𝓘(ℂ,B.model) 𝓘(ℂ,(R).V.model)
local notation "Q" => ModelWithCorners.prod 𝓘(ℂ,B.model) 𝓘(ℂ,Y.model)
local notation "π" => project (Y := (R).V.carrier) p invariant
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [LocallyPathConnectedSpace B.carrier]
  [Nonempty Y.carrier] (D : DeckAtlas p invariant)

local instance : ContinuousConstSMul Γ (R).V.carrier :=
  ⟨fun g => ((R).ρ g).asHom.holomorphic.continuous⟩
local instance : Nonempty (R).V.carrier :=
  let s := Classical.arbitrary B.carrier
  let e := (biholomorphicReconstruction Y A.core A.flat A.fiberHolomorphic
    cover invariant frame free transitive).app (.mk s)
  ⟨e.inv.toFun (Classical.arbitrary Y.carrier)⟩

/-- In the actual complex atlas of the suspension, reconstruction has a
single product expression throughout a neighborhood of the base point. -/
theorem originalReconstruction_in_deckChart (s : B.carrier) :
    ∃ (U : Set B.carrier) (_ : IsOpen U) (_ : s ∈ U),
      U ⊆ (D.domain s : Set B.carrier) ∩ (A.chart (A.indexAt s)).baseSet ∧
      ∃ H : (R).V ≅ Y, ∀ z : T, π z ∈ U →
        A.chart (A.indexAt s) (Φ z) = Prod.map id H.hom.toFun
          ((D.productChart p invariant cover.continuous s) z) := by
  let i := A.indexAt s
  let d := A.chart i
  let O := D.domain s
  let C := D.chart s
  let W := (O : Set B.carrier) ∩ d.baseSet
  have hw : IsOpen W := O.isOpen.inter d.open_baseSet
  have hs : s ∈ W := ⟨D.mem s, A.covers s⟩
  let U := pathComponentIn W s
  have sub : U ⊆ W := pathComponentIn_subset
  let j (b : U) : O := ⟨b.val, (sub b.property).1⟩
  let σ : C(U,E) := ⟨fun b => (C.product.symm (j b,1)).val,
    (C.product.symm.continuous.comp
      ((continuous_subtype_val.subtype_mk _).prodMk continuous_const)).subtype_val⟩
  have law (b : U) : p (σ b) = b.val := by
    change p (C.product.symm (j b,1)).val = b.val
    rw [← C.base, C.product.apply_symm_apply]
  obtain ⟨H,hH⟩ := comparison_localProduct Y A.core A.flat A.fiberHolomorphic
    cover invariant frame free transitive i U (isPathConnected_pathComponentIn hs)
    (fun b hb => (sub hb).2) σ law
  refine ⟨U,hw.pathComponentIn s,mem_pathComponentIn_self hs,sub,H,fun z hz => ?_⟩
  let u := trivialization (Y := (R).V.carrier) p invariant C cover.continuous O.isOpen ⟨s,D.mem s⟩
  let b : U := ⟨π z,hz⟩
  have hu : z ∈ u.source := u.mem_source.2 (sub hz).1
  have rep := trivialization_symm_product p invariant C cover.continuous ⟨s,D.mem s⟩ (j b) (u z).2
  change u.toOpenPartialHomeomorph.symm (π z,(u z).2) = quotientMap (σ b,(u z).2) at rep
  rw [u.symm_apply_mk_proj hu] at rep
  have hproj := geometricReconstruction_projects Y A.core A.flat A.fiberHolomorphic
    cover invariant frame free transitive z
  change d (A.originalEquiv (rec z)) = Prod.map id H.hom.toFun (u z)
  rw [A.originalEquiv_in_chart _ i (show _ ∈ (A.chart i).baseSet by
    change A.core.proj (rec z) ∈ _
    rw [hproj]
    exact (sub hz).2)]
  calc
    _ = A.core.localTriv i (rec (quotientMap (σ b,(u z).2))) := congrArg (fun q : T => A.core.localTriv i (rec q)) rep
    _ = (b.val,H.hom.toFun (u z).2) := hH b _
    _ = _ := by
      apply Prod.ext
      · exact (u.proj_toFun z hu).symm
      · rfl


private theorem comparisonForms (s : B.carrier) :
    ∃ d : Bundle.Trivialization Y.carrier f,
      (∀ x, x ∈ d.source → MDifferentiableAt 𝓘(ℂ,X.model) Q d x) ∧
      (∀ q, q ∈ d.target → MDifferentiableAt Q 𝓘(ℂ,X.model) d.toOpenPartialHomeomorph.symm q) ∧
      ∃ (U : Set B.carrier) (_ : IsOpen U) (_ : s ∈ U),
        U ⊆ (D.domain s : Set B.carrier) ∩ d.baseSet ∧
        ∃ H : (R).V ≅ Y, ∀ z : T, π z ∈ U →
          d (Φ z) = Prod.map id H.hom.toFun ((D.productChart p invariant cover.continuous s) z) :=
  ⟨A.chart (A.indexAt s), A.forward _, A.inverse _,
    A.originalReconstruction_in_deckChart cover invariant frame free transitive D s⟩

/-- The actual reconstruction and its inverse are globally holomorphic. -/
theorem originalReconstruction_biholomorphic :
    letI : ChartedSpace (ModelProd B.model (R).V.model) T := D.complexChartedSpace p invariant cover.continuous
    MDifferentiable P 𝓘(ℂ,X.model) Φ ∧ MDifferentiable 𝓘(ℂ,X.model) P (Φ).symm :=
  differentiable_comparison (X := X) (B := B) (Y := Y) (N := (R).V)
    invariant cover.continuous D Φ (A.originalReconstruction_projects cover invariant frame free transitive)
    (A.comparisonForms cover invariant frame free transitive D)

/-- Biholomorphic identification of the holonomy suspension with the
original complex fibration. -/
def originalBiholomorphism
    (holR : ∀ g : Γ, ContMDiff 𝓘(ℂ,(R).V.model) 𝓘(ℂ,(R).V.model) ⊤ (fun y : (R).V.carrier => g • y)) :
    D.complexManifold (M := B) (N := (R).V) p invariant cover.continuous holR ≅ X :=
  comparisonIso (X := X) (B := B) (Y := Y) (N := (R).V) invariant cover.continuous D Φ
    (A.originalReconstruction_projects cover invariant frame free transitive)
    (A.comparisonForms cover invariant frame free transitive D) holR

omit [TopologicalSpace Γ] [DiscreteTopology Γ] [LocallyPathConnectedSpace B.carrier] [Nonempty Y.carrier] in
/-- The analytic regularity input used by the analytic-order quotient
atlas. The two MDifferentiability conclusions of
`originalReconstruction_biholomorphic` do not need this input. -/
theorem analyticDeckAction
    (regular : ∀ (W : Set (R).V.model) (g : (R).V.model → (R).V.model),
      IsOpen W → DifferentiableOn ℂ g W → ContDiffOn ℂ ⊤ g W) (a : Γ) :
    ContMDiff 𝓘(ℂ,(R).V.model) 𝓘(ℂ,(R).V.model) ⊤ (fun y : (R).V.carrier => a • y) :=
  ((R).ρ a).asHom.contMDiff_of_open_regularity regular

omit [TopologicalSpace Γ] [DiscreteTopology Γ] [LocallyPathConnectedSpace B.carrier] [Nonempty Y.carrier] in
/-- The deck action is analytic by finite-dimensional holomorphic regularity. -/
theorem deckAction_analytic (a : Γ) :
    ContMDiff 𝓘(ℂ,(R).V.model) 𝓘(ℂ,(R).V.model) ⊤ (fun y : (R).V.carrier => a • y) := by
  letI := NormedSpace.restrictScalars ℝ ℂ (R).V.model
  apply A.analyticDeckAction cover invariant frame free transitive _ a
  intro W g hW hg
  exact (MultiComplexRegularity.differentiableOn_analyticOnNhd hW hg).contDiffOn hW.uniqueDiffOn

/-- Reconstruction as an isomorphism of analytic complex manifolds for
the given horizontal product charts; the analytic deck action is derived. -/
def reconstructedBundleIso :
    D.complexManifold (M := B) (N := (R).V) p invariant cover.continuous
      (A.deckAction_analytic cover invariant frame free transitive) ≅ X :=
  A.originalBiholomorphism cover invariant frame free transitive D
    (A.deckAction_analytic cover invariant frame free transitive)

end NonlinearHodge.PaperGeometry.FlatCharts.HorizontalProducts
